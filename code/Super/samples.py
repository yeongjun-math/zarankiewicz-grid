"""Independent endpoint checks of the first and last incidence groups.

Use integer square roots, cache sample tests and sort the full weight list.
These partial checks are separate from the C++ proof over all orders.
"""
from functools import lru_cache
from math import isqrt


def valid_sample(size, floor, weight, total, points, limit):
    cap = total + 2 * points
    if floor > cap:
        return False
    linear = floor - limit - 1
    highest = 1 + (isqrt(linear**2 + 4 * (cap-floor)) - linear) // 2
    highest = min(size, limit - 1, highest)

    def incidences(a, b):
        return (a + isqrt(a*a + 4*a*b*(b-1))) // 2

    incid = min(incidences(size, points), incidences(points, size),
                highest * points)
    spare = total - points
    if weight > 3 * incid + spare * highest:
        return False

    for z in (3, 2):
        allowance = (6-z)*points + z*size*(size-1)//2
        # Compute the best slope exactly as an unreduced rational pair.
        num, den = 0, 1
        for j in range(1, min(limit-1, highest+1)):
            scale = limit-1-j
            penalty = (j-2)**2 if z == 2 else 3*(j-1)*(j-2)//2
            offer = j*scale-penalty
            if offer * den > num * scale:
                num, den = offer, scale
        if (weight - allowance) * den > spare * num:
            return False
    return True


def reference(k, g, index):
    # Search for the last admissible L in the preliminary test by trying
    # successive L. Check the deficit-two and deficit-three counts below it.
    d = k-g
    if g == 7:
        b = (index+1)//2
        missing, min_sum, tau, penalty = index+1, k-12+b, 5, 11
    else:
        b = index
        missing, min_sum, tau, penalty = 2*b+7, k-25+b, 8, 17
    examined = 0
    for rows in range(1, d+1):
        test = lru_cache(maxsize=16384)(valid_sample)
        gap = k - rows
        limit = k if g == 8 and gap <= 10 else rows + tau - b
        low = (k + rows + 3*g - 12 - 2*tau - 2*penalty + 1)//2
        for points in range(max(1, min_sum-rows), rows+1):
            for singles in range(max(0,2*rows-d), rows+1):
                size = singles-missing-points//max(gap-tau,2)
                if size>0 and not test(size, low, size*low, d, points, limit):
                    break
                if gap < (25 if g == 7 else 36):
                    raise ValueError("Gap constraint failed")
                for twos in range(rows-singles+1):
                    large = rows-singles-twos
                    remainder = d-singles-2*twos-3*large
                    if remainder<0 or (not large and remainder):
                        continue
                    examined += 1
                    thresholds = (4+d-rows,8+large+remainder,12+remainder)
                    nums = (singles,twos,max(0,large-remainder))
                    pool = []
                    for t, multiplicity in enumerate(nums, 1):
                        if not multiplicity:
                            continue
                        if t==1:
                            loss = 2*(tau+penalty)
                        elif t==2:
                            loss = 2*tau + (12 if gap < (33 if g==7 else 49) else 8)
                        else:
                            loss = 8 + 3*tau
                        bound = k+g-2*t-2-(loss+t*min(thresholds[t-1:]))//2
                        pool.extend([bound]*multiplicity)
                        discarded = missing-(g==7 and not singles)+points//(gap+1-t-tau)
                        kept = sorted(pool)[:max(0,len(pool)-discarded)]
                        if kept and not test(len(kept), kept[0], sum(kept), d, points, limit):
                            break
                    else:
                        raise ValueError("Unexpected surviving sample")
        test.cache_clear()
    return examined


def verify_samples(g, expected_rows):
    for row in (expected_rows[0], expected_rows[-1]):
        k, *counts, survivors = map(int, row.split(','))
        for index in (0, len(counts)-1):
            if reference(k, g, index)!=counts[index] or survivors!=0:
                raise ValueError("Endpoint cross-check failed")
    print(f"Excess {g}: four independent endpoint counts matched")
