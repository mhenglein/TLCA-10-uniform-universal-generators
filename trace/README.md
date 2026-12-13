# Why a late match protects the first value

Run `./trace/verify.sh` with Lean 4.36.0. This check uses only Lean and Std. It checks the abstract order argument in [issue 2](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/2), independently of any combinator library.

[Trace.detour](Rigidity.lean) bounds the first positive entry in an intermediate word y on every projected path x to y to z, provided z agrees above a fixed cutoff with a fixed word u. The bound depends on x, u and that cutoff. The actual path can have any finite cutoff. Encode unused positions by zeros and add one to every recorded label.

A projection maps positive target positions into earlier computation records, in order, with no increase in value. The same map must give an exact order bijection on the positions above some finite threshold. A different map on the high part would not suffice for the proof.

For example, shifting a constant word one place is a valid projection. A shift of 1,2,3,... fails the high agreement test at every threshold. If the endpoint is empty the source must be bounded. All three cases are checked in Lean.

The proof also checks the passage from one common small source to all its cheap endpoints. Applying the result to SKI still requires head projection, the rank lift and the context argument. See [replay results](audit.log).
