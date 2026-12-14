import json
import hashlib
import time
from math import gcd

def verify_Gp(p, r):
    t0 = time.time()
    m = p - 1
    r_pows = [pow(r, b, p) for b in range(m)]

    def h_mul(h1, h2):
        a1, b1, c1 = h1
        a2, b2, c2 = h2
        return ((a1 + r_pows[b1] * a2) % p, (b1 + b2) % m, (c1 + c2) % m)

    def h_inv(h):
        a, b, c = h
        bi, ci = (-b) % m, (-c) % m
        return ((-r_pows[bi] * a) % p, bi, ci)

    def apply_h(h, v):
        a, b, c = h
        rb, rc = r_pows[b], r_pows[c]
        res = [0] * p
        for j in range(p):
            res[(rb * j + a) % p] = (rc * v[j]) % p
        return tuple(res)

    def g_mul(g1, g2):
        v1, h1 = g1
        v2, h2 = g2
        hv2 = apply_h(h1, v2)
        return (tuple((v1[i] + hv2[i]) % p for i in range(p)), h_mul(h1, h2))

    def g_pow(g, k):
        res = (tuple([0] * p), (0, 0, 0))
        base = g
        while k:
            if k & 1:
                res = g_mul(res, base)
            base = g_mul(base, base)
            k >>= 1
        return res

    def g_ord(g):
        cur = g
        k = 1
        ident = (tuple([0] * p), (0, 0, 0))
        while cur != ident:
            cur = g_mul(cur, g)
            k += 1
        return k

    def to_mat(g):
        v, (a, b, c) = g
        rb, rc = r_pows[b], r_pows[c]
        M = [[0] * (p + 1) for _ in range(p + 1)]
        for j in range(p):
            M[(rb * j + a) % p][j] = rc
            M[j][p] = v[j]
        M[p][p] = 1
        return M

    def mat_mul(A, B):
        n = p + 1
        return [[sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)] for i in range(n)]

    gens = [
        (tuple([1] + [0] * (p - 1)), (0, 0, 0)),
        (tuple([0] * p), (1, 0, 0)),
        (tuple([0] * p), (0, 1, 0)),
        (tuple([0] * p), (0, 0, 1)),
    ]
    for g1 in gens:
        for g2 in gens:
            assert to_mat(g_mul(g1, g2)) == mat_mul(to_mat(g1), to_mat(g2))

    z = (tuple([1] + [0] * (p - 1)), (1, 0, 0))
    assert g_ord(z) == p * p

    H_elems = [(a, b, c) for a in range(p) for b in range(m) for c in range(m)]
    assert len(H_elems) == p * m * m

    def get_im(h):
        a, b, c = h
        rb, rc = r_pows[b], r_pows[c]
        A = [[0] * p for _ in range(p)]
        for i in range(p):
            A[i][i] = 1
        for j in range(p):
            A[(rb * j + a) % p][j] = (A[(rb * j + a) % p][j] - rc) % p
        rows = [[A[i][j] for i in range(p)] for j in range(p)]
        pivots = []
        r_i = 0
        for col in range(p):
            pr = next((i for i in range(r_i, p) if rows[i][col]), None)
            if pr is None:
                continue
            rows[r_i], rows[pr] = rows[pr], rows[r_i]
            inv = pow(rows[r_i][col], p - 2, p)
            rows[r_i] = [(x * inv) % p for x in rows[r_i]]
            for i in range(p):
                if i != r_i and rows[i][col]:
                    f = rows[i][col]
                    rows[i] = [(rows[i][j] - f * rows[r_i][j]) % p for j in range(p)]
            pivots.append(col)
            r_i += 1
        pset = set(pivots)
        return rows[:r_i], pivots, [c for c in range(p) if c not in pset]

    def red(v, imb, pivs):
        w = list(v)
        for row, pc in zip(imb, pivs):
            if w[pc]:
                f = w[pc]
                for j in range(p):
                    w[j] = (w[j] - f * row[j]) % p
        return tuple(w)

    im_data = {h: get_im(h) for h in H_elems}
    seen_h = set()
    h_classes = []
    for h in H_elems:
        if h not in seen_h:
            orb = {h_mul(h_mul(x, h), h_inv(x)) for x in H_elems}
            seen_h |= orb
            h_classes.append((h, len(orb)))

    assert len({pow(r, e, p) for e in range(m)}) == p - 1
    burnside = sum(p ** len(im_data[x][2]) for x in H_elems)
    assert burnside % len(H_elems) == 0
    classes_in_V = burnside // len(H_elems)

    order_dist = {1: 1, p: p**p - 1}
    total_elems = p**p
    classes_out_V = 0
    rat_out_V = 0
    cut_failures = 0

    for h, h_sz in h_classes:
        if h == (0, 0, 0):
            continue
        imb, pivs, fcols = im_data[h]
        kdim = len(fcols)
        cent_h = [x for x in H_elems if h_mul(h_mul(x, h), h_inv(x)) == h]
        assert len(cent_h) * h_sz == len(H_elems)
        im_sz = p ** (p - kdim)
        seen_v = set()
        for mask in range(p**kdim):
            v = [0] * p
            tmp = mask
            for idx_c in fcols:
                v[idx_c] = tmp % p
                tmp //= p
            v = tuple(v)
            if v in seen_v:
                continue
            v_orb = {red(apply_h(x, v), imb, pivs) for x in cent_h}
            seen_v |= v_orb
            classes_out_V += 1
            cls_sz = h_sz * len(v_orb) * im_sz
            total_elems += cls_sz
            g = (v, h)
            o = g_ord(g)
            order_dist[o] = order_dist.get(o, 0) + cls_sz

            ginv = g_pow(g, o - 1)
            sig_self = set()
            sig_inv = set()
            for x in H_elems:
                nh1 = h_mul(h_mul(x, h), h_inv(x))
                b1, p1, _ = im_data[nh1]
                sig_self.add((nh1, red(apply_h(x, v), b1, p1)))

                nh2 = h_mul(h_mul(x, ginv[1]), h_inv(x))
                b2, p2, _ = im_data[nh2]
                sig_inv.add((nh2, red(apply_h(x, ginv[0]), b2, p2)))

            is_rat = True
            for k in range(1, o):
                if gcd(k, o) == 1:
                    gk = g_pow(g, k)
                    bk, pk, _ = im_data[gk[1]]
                    s = (gk[1], red(gk[0], bk, pk))
                    if s not in sig_self:
                        is_rat = False
                        if s not in sig_inv:
                            cut_failures += 1
            if is_rat:
                rat_out_V += 1

    expected_order = (p ** (p + 1)) * (m ** 2)
    assert total_elems == expected_order
    assert cut_failures == 0
    assert order_dist[p * p] == (p - 1) ** 2 * (p ** (p - 1))

    return {
        "prime": p,
        "primitive_root": r,
        "group_order": total_elems,
        "O_p_order": p ** (p + 1),
        "O_p_exponent": p * p,
        "total_conjugacy_classes": classes_in_V + classes_out_V,
        "rational_classes": classes_in_V + rat_out_V,
        "strictly_inverse_semi_rational_classes": classes_out_V - rat_out_V,
        "cut_failures": cut_failures,
        "element_order_distribution": {str(k): v for k, v in sorted(order_dist.items())},
        "elapsed_seconds": round(time.time() - t0, 3),
    }

report = {
    "problem": "Kourovka Notebook 21st Edition (Dec 2026), Problem 20.4(c)",
    "conclusion": "NEGATIVE for both p = 5 and p = 7",
    "results": {
        "G_5": verify_Gp(5, 2),
        "G_7": verify_Gp(7, 3),
    },
}

assert report["results"]["G_5"]["group_order"] == 250000
assert report["results"]["G_5"]["total_conjugacy_classes"] == 115
assert report["results"]["G_5"]["rational_classes"] == 83
assert report["results"]["G_5"]["strictly_inverse_semi_rational_classes"] == 32
assert report["results"]["G_7"]["group_order"] == 207532836
assert report["results"]["G_7"]["total_conjugacy_classes"] == 3689
assert report["results"]["G_7"]["rational_classes"] == 3541
assert report["results"]["G_7"]["strictly_inverse_semi_rational_classes"] == 148

out = json.dumps(report, indent=2, sort_keys=False)
with open("verification_report.json", "w", encoding="utf-8") as f:
    f.write(out + "\n")

with open(__file__, "rb") as sf:
    script_hash = hashlib.sha256(sf.read()).hexdigest()
with open("verification_report.json", "rb") as rf:
    report_hash = hashlib.sha256(rf.read()).hexdigest()

print(out)
print(f"SCRIPT_SHA256={script_hash}")
print(f"REPORT_SHA256={report_hash}")
print("ALL PYTHON ASSERTIONS PASSED!")
