# Decide a nullary rule table

Use Python 3.10 or later. No packages are needed. Run these commands in this folder.

```sh
printf '%s\n' '[[[0,0],[1,1]],[[0,1],[1,0]]]' | python3 ground.py
python3 -B test_ground.py
```

Input row j lists the alternative bodies for symbol j, counting from 0. A body is a symbol index or a pair of bodies. Empty rows are allowed. Application is ordered. In the example, 0 expands to 0 0 or 1 1. Symbol 1 expands to 0 1 or 1 0.

Output fields are `bare` for a closed generator of all trees, `single` for a nontrivial one-hole pattern and `uniform` for any positive number of identical holes. An outer null means no witness exists. Within a pattern, null denotes a hole. Use the same target in every hole. The example returns source 0 with pattern [null, null] for uniform and null for the other two fields. The only use of a free variable, written x, is the empty alphabet with vacuous open witnesses.

## Why the procedure terminates

The [paper](choice.pdf) proves the criterion. The pool has m distinct subtrees including all symbols. Saturating their inverse rule edges gives a profile. At most 2^m profiles occur. If d are realized, each context action is one of at most 3 d^d values including the truncated hole count. Each saturation processes both orders of every pair when the later value leaves the queue. A witness is stored when a value first appears. The action for a single hole has identical input and output, so bare generation can be checked first. Returned witnesses for single and uniform have a proper application root.

This implementation favors readability. It stores full tables and can use substantial time and memory. Python nesting or memory limits can interrupt large inputs. An interrupted run gives no answer. The tests check examples and direct finite reductions independently. They do not establish completeness. The Python source is outside the Lean kernel.
