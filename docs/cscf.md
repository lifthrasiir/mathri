# `mathri_cscf_*`: binary32 `csc`

`cscf` shares its program and proof with `cotf`: see [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_cscf_cr` | [-π/2, π/2] | 55.3 / 8.2<br>(55.3 / 8.2) | 177 / 177<br>(177 / 177) | 179 / 179<br>(179 / 178) | 190 / 190<br>(189 / 189) |
| | All (log-uniform) | 71.1 / 23.3<br>(71.2 / 23.3) | 193 / 191<br>(192 / 189) | 193 / 190<br>(193 / 189) | 203 / 201<br>(208 / 201) |
| `mathri_cscf_cr_x4` | [-π/2, π/2] | 75.1 / 8.0<br>(75.1 / 8.1) | 178 / 45.1<br>(178 / 45.2) | 178 / 45.1<br>(178 / 45.2) | 182 / 45.4<br>(181 / 45.4) |
| | All (log-uniform) | 147 / 22.0<br>(147 / 22.1) | 247 / 62.8<br>(248 / 62.7) | 247 / 62.7<br>(248 / 62.9) | 249 / 62.9<br>(249 / 62.9) |
| `mathri_cscf_cr_x8` | [-π/2, π/2] | 107 / 7.9<br>(108 / 7.9) | 219 / 26.3<br>(220 / 26.2) | 221 / 26.4<br>(221 / 26.4) | 230 / 27.4<br>(230 / 27.4) |
| | All (log-uniform) | 208 / 19.8<br>(208 / 19.8) | 323 / 39.0<br>(322 / 38.9) | 323 / 39.2<br>(321 / 39.0) | 332 / 40.1<br>(332 / 40.1) |
| `mathri_cscf_cr_x16` | [-π/2, π/2] | 153 / 8.2<br>(153 / 8.0) | 287 / 17.4<br>(287 / 17.4) | 289 / 17.6<br>(289 / 17.6) | 300 / 18.1<br>(302 / 18.1) |
| | All (log-uniform) | 324 / 18.1<br>(324 / 18.1) | 465 / 28.2<br>(462 / 28.3) | 467 / 28.4<br>(465 / 28.4) | 476 / 28.9<br>(476 / 28.9) |
