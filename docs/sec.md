# `mathri_sec_*`: binary64 `sec`

`sec` shares its program and proof with `cot`: see [cot.md](cot.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_sec_p0` | [-π/2, π/2] | 85.8 / 17.8<br>(85.9 / 18.0) | 168 / 173<br>(168 / 171) | 168 / 173<br>(168 / 172) | 168 / 173<br>(168 / 172) |
| | All (log-uniform) | 73.7 / 28.6<br>(73.9 / 28.5) | 171 / 170<br>(171 / 170) | 171 / 170<br>(171 / 170) | 171 / 170<br>(171 / 170) |
| `mathri_sec_p0_x2` | [-π/2, π/2] | 87.4 / 13.7<br>(88.4 / 13.6) | 173 / 88.1<br>(173 / 88.2) | 173 / 88.1<br>(173 / 87.8) | 173 / 87.8<br>(173 / 88.2) |
| | All (log-uniform) | 136 / 33.9<br>(136 / 33.8) | 219 / 110<br>(219 / 110) | 219 / 110<br>(219 / 110) | 219 / 110<br>(218 / 110) |
| `mathri_sec_p0_x4` | [-π/2, π/2] | 117 / 13.8<br>(117 / 13.8) | 209 / 49.2<br>(209 / 49.4) | 208 / 49.3<br>(209 / 49.1) | 207 / 49.3<br>(208 / 49.4) |
| | All (log-uniform) | 209 / 36.5<br>(209 / 36.5) | 299 / 73.5<br>(298 / 73.6) | 298 / 73.5<br>(299 / 73.5) | 298 / 73.6<br>(299 / 73.6) |
| `mathri_sec_p0_x8` | [-π/2, π/2] | 141 / 13.0<br>(141 / 13.1) | 245 / 29.6<br>(245 / 29.5) | 245 / 29.6<br>(245 / 29.5) | 245 / 29.6<br>(246 / 29.5) |
| | All (log-uniform) | 318 / 33.8<br>(318 / 34.0) | 423 / 51.4<br>(423 / 51.4) | 423 / 51.5<br>(422 / 51.6) | 423 / 51.5<br>(423 / 51.4) |
