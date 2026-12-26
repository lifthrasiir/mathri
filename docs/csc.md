# `mathri_csc_*`: binary64 `csc`

`csc` shares its program and proof with `cot`: see [cot.md](cot.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_csc_p0` | [-π/2, π/2] | 84.7 / 17.7<br>(84.6 / 17.7) | 167 / 168<br>(167 / 168) | 166 / 168<br>(167 / 168) | 167 / 166<br>(167 / 168) |
| | All (log-uniform) | 95.2 / 29.2<br>(95.2 / 29.0) | 179 / 179<br>(180 / 180) | 179 / 179<br>(181 / 180) | 179 / 179<br>(179 / 180) |
| `mathri_csc_p0_x2` | [-π/2, π/2] | 86.1 / 13.9<br>(85.2 / 13.8) | 171 / 87.0<br>(170 / 87.2) | 171 / 87.0<br>(171 / 87.1) | 171 / 87.0<br>(171 / 87.1) |
| | All (log-uniform) | 145 / 36.7<br>(144 / 36.8) | 226 / 114<br>(226 / 115) | 226 / 114<br>(226 / 114) | 226 / 115<br>(227 / 114) |
| `mathri_csc_p0_x4` | [-π/2, π/2] | 115 / 13.9<br>(115 / 13.9) | 209 / 50.2<br>(209 / 50.5) | 209 / 50.1<br>(210 / 50.3) | 209 / 49.7<br>(210 / 50.5) |
| | All (log-uniform) | 214 / 38.0<br>(214 / 38.2) | 306 / 75.5<br>(307 / 75.5) | 305 / 75.5<br>(307 / 75.4) | 306 / 75.5<br>(307 / 75.4) |
| `mathri_csc_p0_x8` | [-π/2, π/2] | 142 / 13.5<br>(142 / 13.5) | 247 / 29.7<br>(248 / 29.7) | 247 / 29.6<br>(248 / 29.6) | 248 / 29.5<br>(247 / 29.7) |
| | All (log-uniform) | 329 / 35.1<br>(329 / 35.1) | 439 / 53.7<br>(439 / 53.7) | 438 / 53.5<br>(438 / 53.5) | 438 / 53.6<br>(439 / 53.6) |
