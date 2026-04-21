// B+ Tree file storage for ACMOJ 2697
// Key: (string index up to 64 bytes, int value). Unique compound key.
// Supports insert, delete (index, value); find(index) prints all values asc.

#include <cstdio>
#include <cstring>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <list>
#include <vector>

using std::string;

// ---------- Configuration ----------
static const int KEY_LEN = 64;
static const int ORDER_INTERNAL = 80;
static const int ORDER_LEAF = 80;
static const int MIN_INTERNAL = ORDER_INTERNAL / 2;
static const int MIN_LEAF = ORDER_LEAF / 2;

enum NodeType : int { NT_INTERNAL = 0, NT_LEAF = 1 };

struct CompKey {
    char idx[KEY_LEN];
    int val;

    CompKey() { memset(idx, 0, KEY_LEN); val = 0; }
    CompKey(const char *s, int v) {
        memset(idx, 0, KEY_LEN);
        strncpy(idx, s, KEY_LEN);
        val = v;
    }
    int cmp(const CompKey &o) const {
        int c = memcmp(idx, o.idx, KEY_LEN);
        if (c != 0) return c;
        if (val < o.val) return -1;
        if (val > o.val) return 1;
        return 0;
    }
    bool operator<(const CompKey &o) const { return cmp(o) < 0; }
    bool operator==(const CompKey &o) const { return cmp(o) == 0; }
};

struct InternalNode {
    int type;
    int n;
    CompKey keys[ORDER_INTERNAL + 1];       // +1 overflow slot
    long long children[ORDER_INTERNAL + 2]; // +1 overflow slot
};

struct LeafNode {
    int type;
    int n;
    long long prev;
    long long next;
    CompKey keys[ORDER_LEAF + 1];
};

struct Header {
    long long root;
    long long freeHead;
    long long fileEnd;
    int rootIsLeaf;
    int pad;
};

static const int BLOCK_SIZE =
    (sizeof(InternalNode) > sizeof(LeafNode)) ? (int)sizeof(InternalNode) : (int)sizeof(LeafNode);

// ---------- Buffer pool ----------
// Each block is stored in memory as a fixed-size buffer. Persisted on exit.
struct Page {
    long long off;
    std::vector<char> data;
    bool dirty;
};

static FILE *fp = nullptr;
static std::unordered_map<long long, Page*> pageMap;
static std::vector<Page*> allPages;

static void openFile(const char *name) {
    fp = fopen(name, "rb+");
    bool fresh = false;
    if (!fp) {
        fp = fopen(name, "wb+");
        if (!fp) { perror("fopen"); exit(1); }
        fresh = true;
    }
    if (fresh) {
        Header h;
        h.root = 0;
        h.freeHead = 0;
        h.fileEnd = sizeof(Header);
        h.rootIsLeaf = 1;
        h.pad = 0;
        fseek(fp, 0, SEEK_SET);
        fwrite(&h, sizeof(Header), 1, fp);
        fflush(fp);
    }
}

static Page* getPage(long long off) {
    auto it = pageMap.find(off);
    if (it != pageMap.end()) return it->second;
    Page *p = new Page();
    p->off = off;
    p->data.resize(BLOCK_SIZE, 0);
    p->dirty = false;
    fseek(fp, off, SEEK_SET);
    fread(p->data.data(), BLOCK_SIZE, 1, fp);
    pageMap[off] = p;
    allPages.push_back(p);
    return p;
}

// For a freshly allocated page we don't need to read from disk.
static Page* newPage(long long off) {
    Page *p = new Page();
    p->off = off;
    p->data.resize(BLOCK_SIZE, 0);
    p->dirty = true;
    pageMap[off] = p;
    allPages.push_back(p);
    return p;
}

static void markDirty(Page *p) { p->dirty = true; }

static void flushAll(const Header &h) {
    for (Page *p : allPages) {
        if (p->dirty) {
            fseek(fp, p->off, SEEK_SET);
            fwrite(p->data.data(), BLOCK_SIZE, 1, fp);
        }
        delete p;
    }
    pageMap.clear();
    allPages.clear();
    fseek(fp, 0, SEEK_SET);
    fwrite(&h, sizeof(Header), 1, fp);
    fflush(fp);
}

static Header readHeader() {
    Header h;
    fseek(fp, 0, SEEK_SET);
    fread(&h, sizeof(Header), 1, fp);
    return h;
}

static InternalNode* asInternal(Page *p) { return reinterpret_cast<InternalNode*>(p->data.data()); }
static LeafNode* asLeaf(Page *p) { return reinterpret_cast<LeafNode*>(p->data.data()); }
static int nodeType(Page *p) { return *reinterpret_cast<int*>(p->data.data()); }

// ---------- Allocation ----------
static long long allocBlock(Header &h) {
    if (h.freeHead != 0) {
        long long off = h.freeHead;
        // read next
        Page *p = getPage(off);
        long long nxt = *reinterpret_cast<long long*>(p->data.data());
        h.freeHead = nxt;
        // mark content as fresh (zero). Page stays in memory; contents will be overwritten by caller.
        memset(p->data.data(), 0, BLOCK_SIZE);
        p->dirty = true;
        return off;
    }
    long long off = h.fileEnd;
    h.fileEnd += BLOCK_SIZE;
    newPage(off);
    return off;
}
static void freeBlock(Header &h, long long off) {
    Page *p = getPage(off);
    *reinterpret_cast<long long*>(p->data.data()) = h.freeHead;
    p->dirty = true;
    h.freeHead = off;
}

// ---------- B+ tree ops ----------
static int upperBoundInternal(const InternalNode *node, const CompKey &k) {
    int lo = 0, hi = node->n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (node->keys[mid].cmp(k) <= 0) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}
static int lowerBoundLeaf(const LeafNode *leaf, const CompKey &k) {
    int lo = 0, hi = leaf->n;
    while (lo < hi) {
        int mid = (lo + hi) >> 1;
        if (leaf->keys[mid].cmp(k) < 0) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static long long findLeaf(Header &h, const CompKey &k) {
    if (h.root == 0) return 0;
    long long off = h.root;
    int isLeaf = h.rootIsLeaf;
    while (!isLeaf) {
        Page *p = getPage(off);
        InternalNode *in = asInternal(p);
        int idx = upperBoundInternal(in, k);
        off = in->children[idx];
        Page *cp = getPage(off);
        isLeaf = (nodeType(cp) == NT_LEAF);
    }
    return off;
}

struct InsertResult {
    bool split;
    CompKey sepKey;
    long long rightOff;
};

static InsertResult insertRec(Header &h, long long nodeOff, int isLeaf, const CompKey &k) {
    InsertResult res; res.split = false;
    if (isLeaf) {
        Page *p = getPage(nodeOff);
        LeafNode *leaf = asLeaf(p);
        int i = lowerBoundLeaf(leaf, k);
        if (i < leaf->n && leaf->keys[i] == k) return res;
        for (int j = leaf->n; j > i; --j) leaf->keys[j] = leaf->keys[j - 1];
        leaf->keys[i] = k;
        leaf->n++;
        p->dirty = true;
        if (leaf->n < ORDER_LEAF) return res;
        // split
        long long rightOff = allocBlock(h);
        Page *rp = getPage(rightOff);
        // Re-fetch leaf pointer (vector may not have reallocated but safe)
        p = getPage(nodeOff);
        leaf = asLeaf(p);
        LeafNode *right = asLeaf(rp);
        right->type = NT_LEAF;
        int half = leaf->n / 2;
        right->n = leaf->n - half;
        for (int j = 0; j < right->n; ++j) right->keys[j] = leaf->keys[half + j];
        leaf->n = half;
        right->prev = nodeOff;
        right->next = leaf->next;
        if (leaf->next != 0) {
            Page *nx = getPage(leaf->next);
            asLeaf(nx)->prev = rightOff;
            nx->dirty = true;
        }
        leaf->next = rightOff;
        p->dirty = true;
        rp->dirty = true;
        res.split = true;
        res.sepKey = right->keys[0];
        res.rightOff = rightOff;
        return res;
    } else {
        Page *p = getPage(nodeOff);
        InternalNode *in = asInternal(p);
        int idx = upperBoundInternal(in, k);
        long long childOff = in->children[idx];
        Page *cp = getPage(childOff);
        int cType = nodeType(cp);
        InsertResult cr = insertRec(h, childOff, cType == NT_LEAF, k);
        if (!cr.split) return res;
        // reload p (getPage may have allocated new pages; pointers in vector remain valid since Page objects are heap-allocated)
        p = getPage(nodeOff);
        in = asInternal(p);
        for (int j = in->n; j > idx; --j) in->keys[j] = in->keys[j - 1];
        for (int j = in->n + 1; j > idx + 1; --j) in->children[j] = in->children[j - 1];
        in->keys[idx] = cr.sepKey;
        in->children[idx + 1] = cr.rightOff;
        in->n++;
        p->dirty = true;
        if (in->n < ORDER_INTERNAL) return res;
        // split internal
        long long rightOff = allocBlock(h);
        Page *rp = getPage(rightOff);
        p = getPage(nodeOff);
        in = asInternal(p);
        InternalNode *right = asInternal(rp);
        right->type = NT_INTERNAL;
        int mid = in->n / 2;
        CompKey pushUp = in->keys[mid];
        right->n = in->n - mid - 1;
        for (int j = 0; j < right->n; ++j) right->keys[j] = in->keys[mid + 1 + j];
        for (int j = 0; j <= right->n; ++j) right->children[j] = in->children[mid + 1 + j];
        in->n = mid;
        p->dirty = true;
        rp->dirty = true;
        res.split = true;
        res.sepKey = pushUp;
        res.rightOff = rightOff;
        return res;
    }
}

static void insertKey(Header &h, const CompKey &k) {
    if (h.root == 0) {
        long long off = allocBlock(h);
        Page *p = getPage(off);
        LeafNode *leaf = asLeaf(p);
        leaf->type = NT_LEAF;
        leaf->n = 1;
        leaf->prev = 0;
        leaf->next = 0;
        leaf->keys[0] = k;
        p->dirty = true;
        h.root = off;
        h.rootIsLeaf = 1;
        return;
    }
    InsertResult r = insertRec(h, h.root, h.rootIsLeaf, k);
    if (r.split) {
        long long nrOff = allocBlock(h);
        Page *p = getPage(nrOff);
        InternalNode *nr = asInternal(p);
        nr->type = NT_INTERNAL;
        nr->n = 1;
        nr->keys[0] = r.sepKey;
        nr->children[0] = h.root;
        nr->children[1] = r.rightOff;
        p->dirty = true;
        h.root = nrOff;
        h.rootIsLeaf = 0;
    }
}

// ---------- Delete ----------
static void handleUnderflow(Header &h, long long parentOff, int childIdx) {
    Page *pp = getPage(parentOff);
    InternalNode *parent = asInternal(pp);
    long long childOff = parent->children[childIdx];
    Page *cp = getPage(childOff);
    int cType = nodeType(cp);

    if (cType == NT_LEAF) {
        LeafNode *child = asLeaf(cp);
        if (childIdx > 0) {
            long long leftOff = parent->children[childIdx - 1];
            Page *lp = getPage(leftOff);
            LeafNode *left = asLeaf(lp);
            if (left->n > MIN_LEAF) {
                for (int j = child->n; j > 0; --j) child->keys[j] = child->keys[j - 1];
                child->keys[0] = left->keys[left->n - 1];
                child->n++;
                left->n--;
                parent->keys[childIdx - 1] = child->keys[0];
                lp->dirty = cp->dirty = pp->dirty = true;
                return;
            }
        }
        if (childIdx < parent->n) {
            long long rightOff = parent->children[childIdx + 1];
            Page *rp = getPage(rightOff);
            LeafNode *right = asLeaf(rp);
            if (right->n > MIN_LEAF) {
                child->keys[child->n++] = right->keys[0];
                for (int j = 0; j < right->n - 1; ++j) right->keys[j] = right->keys[j + 1];
                right->n--;
                parent->keys[childIdx] = right->keys[0];
                rp->dirty = cp->dirty = pp->dirty = true;
                return;
            }
        }
        // Merge
        if (childIdx > 0) {
            long long leftOff = parent->children[childIdx - 1];
            Page *lp = getPage(leftOff);
            LeafNode *left = asLeaf(lp);
            for (int j = 0; j < child->n; ++j) left->keys[left->n + j] = child->keys[j];
            left->n += child->n;
            left->next = child->next;
            if (child->next != 0) {
                Page *nx = getPage(child->next);
                asLeaf(nx)->prev = leftOff;
                nx->dirty = true;
            }
            lp->dirty = true;
            freeBlock(h, childOff);
            for (int j = childIdx - 1; j < parent->n - 1; ++j) parent->keys[j] = parent->keys[j + 1];
            for (int j = childIdx; j < parent->n; ++j) parent->children[j] = parent->children[j + 1];
            parent->n--;
            pp->dirty = true;
        } else {
            long long rightOff = parent->children[childIdx + 1];
            Page *rp = getPage(rightOff);
            LeafNode *right = asLeaf(rp);
            for (int j = 0; j < right->n; ++j) child->keys[child->n + j] = right->keys[j];
            child->n += right->n;
            child->next = right->next;
            if (right->next != 0) {
                Page *nx = getPage(right->next);
                asLeaf(nx)->prev = childOff;
                nx->dirty = true;
            }
            cp->dirty = true;
            freeBlock(h, rightOff);
            for (int j = childIdx; j < parent->n - 1; ++j) parent->keys[j] = parent->keys[j + 1];
            for (int j = childIdx + 1; j < parent->n; ++j) parent->children[j] = parent->children[j + 1];
            parent->n--;
            pp->dirty = true;
        }
    } else {
        InternalNode *child = asInternal(cp);
        if (childIdx > 0) {
            long long leftOff = parent->children[childIdx - 1];
            Page *lp = getPage(leftOff);
            InternalNode *left = asInternal(lp);
            if (left->n > MIN_INTERNAL) {
                for (int j = child->n; j > 0; --j) child->keys[j] = child->keys[j - 1];
                for (int j = child->n + 1; j > 0; --j) child->children[j] = child->children[j - 1];
                child->keys[0] = parent->keys[childIdx - 1];
                child->children[0] = left->children[left->n];
                child->n++;
                parent->keys[childIdx - 1] = left->keys[left->n - 1];
                left->n--;
                lp->dirty = cp->dirty = pp->dirty = true;
                return;
            }
        }
        if (childIdx < parent->n) {
            long long rightOff = parent->children[childIdx + 1];
            Page *rp = getPage(rightOff);
            InternalNode *right = asInternal(rp);
            if (right->n > MIN_INTERNAL) {
                child->keys[child->n] = parent->keys[childIdx];
                child->children[child->n + 1] = right->children[0];
                child->n++;
                parent->keys[childIdx] = right->keys[0];
                for (int j = 0; j < right->n - 1; ++j) right->keys[j] = right->keys[j + 1];
                for (int j = 0; j < right->n; ++j) right->children[j] = right->children[j + 1];
                right->n--;
                rp->dirty = cp->dirty = pp->dirty = true;
                return;
            }
        }
        if (childIdx > 0) {
            long long leftOff = parent->children[childIdx - 1];
            Page *lp = getPage(leftOff);
            InternalNode *left = asInternal(lp);
            left->keys[left->n] = parent->keys[childIdx - 1];
            for (int j = 0; j < child->n; ++j) left->keys[left->n + 1 + j] = child->keys[j];
            for (int j = 0; j <= child->n; ++j) left->children[left->n + 1 + j] = child->children[j];
            left->n += 1 + child->n;
            lp->dirty = true;
            freeBlock(h, childOff);
            for (int j = childIdx - 1; j < parent->n - 1; ++j) parent->keys[j] = parent->keys[j + 1];
            for (int j = childIdx; j < parent->n; ++j) parent->children[j] = parent->children[j + 1];
            parent->n--;
            pp->dirty = true;
        } else {
            long long rightOff = parent->children[childIdx + 1];
            Page *rp = getPage(rightOff);
            InternalNode *right = asInternal(rp);
            child->keys[child->n] = parent->keys[childIdx];
            for (int j = 0; j < right->n; ++j) child->keys[child->n + 1 + j] = right->keys[j];
            for (int j = 0; j <= right->n; ++j) child->children[child->n + 1 + j] = right->children[j];
            child->n += 1 + right->n;
            cp->dirty = true;
            freeBlock(h, rightOff);
            for (int j = childIdx; j < parent->n - 1; ++j) parent->keys[j] = parent->keys[j + 1];
            for (int j = childIdx + 1; j < parent->n; ++j) parent->children[j] = parent->children[j + 1];
            parent->n--;
            pp->dirty = true;
        }
    }
}

static bool deleteRec(Header &h, long long nodeOff, int isLeaf, const CompKey &k) {
    if (isLeaf) {
        Page *p = getPage(nodeOff);
        LeafNode *leaf = asLeaf(p);
        int i = lowerBoundLeaf(leaf, k);
        if (i >= leaf->n || !(leaf->keys[i] == k)) return false;
        for (int j = i; j < leaf->n - 1; ++j) leaf->keys[j] = leaf->keys[j + 1];
        leaf->n--;
        p->dirty = true;
        return leaf->n < MIN_LEAF;
    } else {
        Page *p = getPage(nodeOff);
        InternalNode *in = asInternal(p);
        int idx = upperBoundInternal(in, k);
        long long childOff = in->children[idx];
        Page *cp = getPage(childOff);
        int cType = nodeType(cp);
        bool childUnder = deleteRec(h, childOff, cType == NT_LEAF, k);
        if (childUnder) {
            handleUnderflow(h, nodeOff, idx);
            p = getPage(nodeOff);
            in = asInternal(p);
        }
        return in->n < MIN_INTERNAL;
    }
}

static void deleteKey(Header &h, const CompKey &k) {
    if (h.root == 0) return;
    deleteRec(h, h.root, h.rootIsLeaf, k);
    if (h.rootIsLeaf) {
        Page *p = getPage(h.root);
        LeafNode *leaf = asLeaf(p);
        if (leaf->n == 0) {
            freeBlock(h, h.root);
            h.root = 0;
            h.rootIsLeaf = 1;
        }
    } else {
        Page *p = getPage(h.root);
        InternalNode *in = asInternal(p);
        if (in->n == 0) {
            long long onlyChild = in->children[0];
            freeBlock(h, h.root);
            h.root = onlyChild;
            Page *cp = getPage(onlyChild);
            h.rootIsLeaf = (nodeType(cp) == NT_LEAF) ? 1 : 0;
        }
    }
}

// ---------- Find ----------
static char outbuf[1 << 20];
static int outlen = 0;
static inline void outChar(char c) {
    if (outlen == (int)sizeof(outbuf)) { fwrite(outbuf, 1, outlen, stdout); outlen = 0; }
    outbuf[outlen++] = c;
}
static inline void outStr(const char *s) {
    while (*s) outChar(*s++);
}
static inline void outInt(int v) {
    char tmp[16]; int len = 0;
    if (v == 0) { outChar('0'); return; }
    unsigned int uv;
    if (v < 0) { outChar('-'); uv = (unsigned int)(-(long long)v); }
    else uv = (unsigned int)v;
    while (uv) { tmp[len++] = '0' + uv % 10; uv /= 10; }
    while (len--) outChar(tmp[len]);
}
static void flushOut() {
    if (outlen) { fwrite(outbuf, 1, outlen, stdout); outlen = 0; }
}

static void findKey(Header &h, const char *idx) {
    if (h.root == 0) { outStr("null\n"); return; }
    CompKey lo(idx, INT32_MIN);
    long long leafOff = findLeaf(h, lo);
    if (leafOff == 0) { outStr("null\n"); return; }
    char target[KEY_LEN];
    memset(target, 0, KEY_LEN);
    strncpy(target, idx, KEY_LEN);
    bool first = true;
    while (leafOff != 0) {
        Page *p = getPage(leafOff);
        LeafNode *leaf = asLeaf(p);
        int i = lowerBoundLeaf(leaf, lo);
        bool stop = false;
        for (; i < leaf->n; ++i) {
            int c = memcmp(leaf->keys[i].idx, target, KEY_LEN);
            if (c != 0) { stop = true; break; }
            if (!first) outChar(' ');
            first = false;
            outInt(leaf->keys[i].val);
        }
        if (stop) break;
        leafOff = leaf->next;
    }
    if (first) outStr("null\n");
    else outChar('\n');
}

// ---------- Main ----------
static char inbuf[1 << 20];
static int inpos = 0, inend = 0;
static inline int gc() {
    if (inpos == inend) {
        inend = (int)fread(inbuf, 1, sizeof(inbuf), stdin);
        inpos = 0;
        if (inend == 0) return -1;
    }
    return (unsigned char)inbuf[inpos++];
}
static inline int readInt() {
    int c = gc();
    while (c != -1 && (c == ' ' || c == '\n' || c == '\r' || c == '\t')) c = gc();
    int sign = 1;
    if (c == '-') { sign = -1; c = gc(); }
    int v = 0;
    while (c >= '0' && c <= '9') { v = v * 10 + c - '0'; c = gc(); }
    return v * sign;
}
static inline int readToken(char *buf, int maxlen) {
    int c = gc();
    while (c != -1 && (c == ' ' || c == '\n' || c == '\r' || c == '\t')) c = gc();
    int len = 0;
    while (c != -1 && c != ' ' && c != '\n' && c != '\r' && c != '\t') {
        if (len < maxlen - 1) buf[len++] = (char)c;
        c = gc();
    }
    buf[len] = 0;
    return len;
}

int main() {
    openFile("bpt.db");
    Header h = readHeader();
    int n = readInt();
    char cmd[32];
    char idx[128];
    for (int i = 0; i < n; ++i) {
        readToken(cmd, sizeof(cmd));
        if (cmd[0] == 'i') {
            readToken(idx, sizeof(idx));
            int v = readInt();
            CompKey k(idx, v);
            insertKey(h, k);
        } else if (cmd[0] == 'd') {
            readToken(idx, sizeof(idx));
            int v = readInt();
            CompKey k(idx, v);
            deleteKey(h, k);
        } else {
            readToken(idx, sizeof(idx));
            findKey(h, idx);
        }
    }
    flushOut();
    flushAll(h);
    fclose(fp);
    return 0;
}
