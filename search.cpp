// Deterministic local search for the two planar witnesses.  C++17.
// Usage: search 29 or search 30. Prints the best layout seen in 5000 moves.
// This is a discovery algorithm. The separate checks verify the result.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>

namespace {
constexpr int stride = 64, span = 32 * stride, target = 9;
// The padding makes both neighbours of every valid site addressable.
// The row stride exceeds twice the largest permitted coordinate.
bool data[span * 3] = {};
bool* present = data + span;
int counts[span] = {};
bool relevant[span] = {};
std::vector<int> marks, slots, shifts;

int sample(int limit) {
    static std::mt19937 generator(12345);
    return static_cast<int>(generator() % limit);
}

int penalty(int count) {
    int deficit = target - count;
    if (deficit > 0) return 10000 * deficit + 300 + 200 * deficit * deficit;
    if (deficit == 0) return 300;
    if (deficit == -1) return 40;
    if (deficit == -2) return 8;
    return 0;
}

// Inserting the site joins two paths. The matching size increases by
// one exactly when at least one neighbouring run has odd length.
bool changes_matching(int p, int d) {
    int a = p+d, b = p-d;
    while (present[a]) a += d;
    while (present[b]) b -= d;
    return (a-p)/d % 2 == 0 || (p-b)/d % 2 == 0;
}

int toggle(int p, bool commit) {
    int delta = present[p] ? -1 : 1;
    int score = 0;
    for (int q : marks) {
        if (q == p) continue;
        int d = std::abs(q-p);
        if (!relevant[d] || (q < p && present[p+d])) continue;
        if (!commit && counts[d] > target+3) continue;
        if ((present[2*p-q] || present[2*q-p]) && !changes_matching(p,d)) continue;
        score += penalty(counts[d] + delta) - penalty(counts[d]);
        if (commit) counts[d] += delta;
    }
    if (commit) {
        present[p] = !present[p];
        if (present[p]) marks.push_back(p);
        else {
            auto it = std::find(marks.begin(),marks.end(),p);
            *it = marks.back();
            marks.pop_back();
        }
    }
    return score;
}
}

int main(int argc, char** argv) {
    int width = argc == 2 ? std::atoi(argv[1]) : 0;
    if (width != 29 && width != 30) return 2;
    int n = width-3;
    for (int x=0; x<width; ++x)
        for (int y=0; y<width; ++y) slots.push_back(x*stride+y);
    for (int dx=0; dx<=n; ++dx)
        for (int dy=-n; dy<=n; ++dy) {
            int d = dx*stride+dy;
            if (d <= 0) continue;
            shifts.push_back(d);
            relevant[d] = true;
        }
    for (int p : slots) toggle(p,true);
    int ban[span] = {};
    std::vector<int> best = marks;
    for (int t=1; t<=5000; ++t) {
        int missing = 0;
        for (int d : shifts) missing += std::max(0,target-counts[d]);
        if (!missing && marks.size() < best.size()) best = marks;
        bool remove = !missing || marks.size() >= best.size();
        int choice = -1, low = 1000000000, pick = 0;
        if (!remove) {
            int j = sample(missing);
            for (int d : shifts) if (counts[d] < target) {
                if (j < target-counts[d]) {pick = d; break;}
                j -= target-counts[d];
            }
        }
        for (int p : (remove ? marks : slots)) {
            if (present[p] != remove || ban[p] > t) continue;
            if (!remove && !present[p+pick] && !present[p-pick]) continue;
            int score = toggle(p,false) + sample(40);
            if (score < low) {choice = p; low = score;}
        }
        if (choice < 0)
            for (int p : slots) if (!present[p]) {choice = p; break;}
        if (choice < 0) return 1;
        toggle(choice,true);
        ban[choice] = t + 1 + sample(12);
    }
    std::sort(best.begin(),best.end());
    for (int p : best) std::cout << p/stride << " " << p%stride << "\n";
}
