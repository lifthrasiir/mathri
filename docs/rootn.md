# `mathri_rootnf_*`, `mathri_rootn_*`: the `n`-th root

`rootn(x, n)` of C23 (7.12.7.8, F.10.4.8), `x^(1/n)` for an `int64_t n`, in binary32 (`rootnf`)
and binary64 (`rootn`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_rootn_cr` | (0, π/2] × ±{1, 2, 3, 4} | 68.8 / 17.1<br>(100 / 34.8) | 180 / 180<br>(207 / 208) | 181 / 181<br>(208 / 208) | 181 / 179<br>(207 / 208) |
| | All (log-uniform) | 101 / 33.9<br>(131 / 49.6) | 220 / 219<br>(256 / 255) | 220 / 219<br>(256 / 256) | 221 / 220<br>(258 / 256) |
| `mathri_rootn_cr_x2` | (0, π/2] × ±{1, 2, 3, 4} | 87.3 / 20.2<br>(109 / 31.4) | 197 / 98.6<br>(220 / 111) | 197 / 98.9<br>(220 / 111) | 198 / 98.2<br>(222 / 111) |
| | All (log-uniform) | 153 / 44.5<br>(189 / 60.0) | 263 / 132<br>(303 / 152) | 263 / 132<br>(302 / 152) | 264 / 133<br>(303 / 153) |
| `mathri_rootn_cr_x4` | (0, π/2] × ±{1, 2, 3, 4} | 115 / 19.5<br>(150 / 29.6) | 247 / 59.1<br>(282 / 67.9) | 245 / 58.9<br>(284 / 68.3) | 255 / 60.9<br>(293 / 70.3) |
| | All (log-uniform) | 229 / 45.5<br>(311 / 73.0) | 379 / 92.3<br>(451 / 110) | 380 / 92.5<br>(452 / 111) | 391 / 94.5<br>(461 / 113) |
| `mathri_rootn_cr_x8` | (0, π/2] × ±{1, 2, 3, 4} | 153 / 19.1<br>(225 / 27.2) | 318 / 38.7<br>(402 / 49.1) | 320 / 38.9<br>(403 / 49.2) | 333 / 41.2<br>(414 / 50.8) |
| | All (log-uniform) | 428 / 51.7<br>(553 / 67.0) | 606 / 75.1<br>(737 / 91.3) | 606 / 75.3<br>(737 / 91.3) | 616 / 76.6<br>(747 / 92.6) |
| `mathri_rootn_p0` | (0, π/2] × ±{1, 2, 3, 4} | 66.9 / 13.1<br>(94.6 / 27.8) | 146 / 147<br>(182 / 184) | 147 / 146<br>(186 / 184) | 147 / 146<br>(182 / 184) |
| | All (log-uniform) | 96.2 / 27.8<br>(125 / 40.6) | 179 / 178<br>(212 / 212) | 179 / 178<br>(213 / 213) | 179 / 178<br>(212 / 212) |
| `mathri_rootn_p0_x2` | (0, π/2] × ±{1, 2, 3, 4} | 83.8 / 16.6<br>(99.1 / 25.1) | 168 / 85.2<br>(187 / 94.5) | 168 / 85.8<br>(186 / 94.5) | 169 / 85.8<br>(185 / 93.9) |
| | All (log-uniform) | 140 / 38.7<br>(173 / 51.6) | 226 / 114<br>(263 / 132) | 227 / 114<br>(262 / 132) | 226 / 114<br>(262 / 132) |
| `mathri_rootn_p0_x4` | (0, π/2] × ±{1, 2, 3, 4} | 110 / 16.1<br>(135 / 24.1) | 206 / 49.0<br>(237 / 56.5) | 206 / 49.0<br>(238 / 56.7) | 206 / 49.0<br>(238 / 56.6) |
| | All (log-uniform) | 205 / 39.7<br>(273 / 64.4) | 333 / 80.2<br>(395 / 95.8) | 333 / 80.3<br>(396 / 95.8) | 333 / 80.2<br>(395 / 95.7) |
| `mathri_rootn_p0_x8` | (0, π/2] × ±{1, 2, 3, 4} | 146 / 15.8<br>(196 / 22.2) | 271 / 33.2<br>(335 / 40.0) | 272 / 32.9<br>(335 / 40.1) | 273 / 32.8<br>(335 / 40.0) |
| | All (log-uniform) | 383 / 45.7<br>(500 / 60.0) | 515 / 63.6<br>(645 / 79.4) | 514 / 63.6<br>(646 / 79.4) | 514 / 63.6<br>(646 / 79.3) |
| `mathri_rootn_p12` | (0, π/2] × ±{1, 2, 3, 4} | 63.3 / 9.2<br>(77.7 / 11.7) | 142 / 143<br>(157 / 158) | 142 / 143<br>(157 / 158) | 142 / 143<br>(158 / 158) |
| | All (log-uniform) | 95.5 / 25.2<br>(115 / 31.2) | 175 / 174<br>(197 / 197) | 176 / 174<br>(197 / 197) | 176 / 174<br>(197 / 197) |
| `mathri_rootn_p12_x2` | (0, π/2] × ±{1, 2, 3, 4} | 79.4 / 11.7<br>(92.5 / 14.6) | 165 / 83.5<br>(180 / 90.8) | 165 / 83.4<br>(179 / 90.3) | 165 / 83.8<br>(181 / 90.7) |
| | All (log-uniform) | 140 / 36.6<br>(166 / 44.0) | 225 / 114<br>(254 / 128) | 225 / 114<br>(254 / 128) | 226 / 114<br>(254 / 128) |
| `mathri_rootn_p12_x4` | (0, π/2] × ±{1, 2, 3, 4} | 103 / 12.2<br>(118 / 15.2) | 203 / 48.6<br>(214 / 51.5) | 203 / 48.4<br>(214 / 51.8) | 203 / 48.5<br>(214 / 51.6) |
| | All (log-uniform) | 192 / 35.0<br>(230 / 43.0) | 314 / 75.8<br>(359 / 87.0) | 315 / 76.0<br>(359 / 86.8) | 316 / 75.9<br>(359 / 86.8) |
| `mathri_rootn_p12_x8` | (0, π/2] × ±{1, 2, 3, 4} | 119 / 11.6<br>(138 / 13.2) | 236 / 28.2<br>(255 / 30.6) | 236 / 28.2<br>(253 / 30.6) | 236 / 28.2<br>(255 / 30.7) |
| | All (log-uniform) | 340 / 42.0<br>(416 / 50.7) | 471 / 57.7<br>(543 / 66.9) | 471 / 57.7<br>(545 / 67.1) | 469 / 57.7<br>(543 / 67.0) |
| `mathri_rootn_p25` | (0, π/2] × ±{1, 2, 3, 4} | 60.2 / 9.0<br>(71.1 / 10.2) | 145 / 140<br>(151 / 152) | 146 / 140<br>(151 / 152) | 146 / 140<br>(152 / 152) |
| | All (log-uniform) | 93.1 / 24.9<br>(111 / 30.1) | 176 / 174<br>(194 / 193) | 176 / 174<br>(193 / 193) | 176 / 174<br>(193 / 193) |
| `mathri_rootn_p25_x2` | (0, π/2] × ±{1, 2, 3, 4} | 77.2 / 11.1<br>(87.2 / 13.1) | 161 / 81.5<br>(176 / 88.8) | 162 / 81.4<br>(174 / 88.7) | 161 / 81.5<br>(176 / 88.9) |
| | All (log-uniform) | 138 / 36.2<br>(164 / 43.1) | 223 / 112<br>(251 / 127) | 223 / 112<br>(251 / 127) | 223 / 112<br>(251 / 127) |
| `mathri_rootn_p25_x4` | (0, π/2] × ±{1, 2, 3, 4} | 99.4 / 11.5<br>(112 / 13.8) | 198 / 47.5<br>(206 / 49.8) | 197 / 47.5<br>(205 / 49.7) | 198 / 47.4<br>(205 / 49.7) |
| | All (log-uniform) | 190 / 34.3<br>(226 / 42.0) | 314 / 75.6<br>(355 / 85.8) | 314 / 75.8<br>(355 / 85.7) | 314 / 75.8<br>(355 / 85.7) |
| `mathri_rootn_p25_x8` | (0, π/2] × ±{1, 2, 3, 4} | 112 / 10.5<br>(123 / 12.1) | 221 / 26.6<br>(235 / 28.4) | 222 / 26.6<br>(236 / 28.4) | 221 / 26.6<br>(236 / 28.5) |
| | All (log-uniform) | 321 / 39.4<br>(403 / 49.4) | 465 / 57.1<br>(532 / 65.6) | 466 / 57.1<br>(531 / 65.8) | 466 / 57.1<br>(533 / 65.5) |
| `mathri_rootn_in` | (0, π/2] × ±{1, 2, 3, 4} | 72.4 / 21.0<br>(95.2 / 35.1) | 158 / 158<br>(183 / 185) | 158 / 158<br>(183 / 185) | 158 / 158<br>(183 / 185) |
| | All (log-uniform) | 109 / 37.9<br>(138 / 53.8) | 197 / 197<br>(231 / 231) | 197 / 197<br>(231 / 232) | 197 / 197<br>(231 / 232) |
| `mathri_rootn_in_x2` | (0, π/2] × ±{1, 2, 3, 4} | 95.2 / 23.5<br>(112 / 34.5) | 196 / 98.6<br>(212 / 108) | 196 / 99.2<br>(213 / 108) | 196 / 99.0<br>(212 / 108) |
| | All (log-uniform) | 165 / 48.5<br>(199 / 66.0) | 258 / 131<br>(296 / 149) | 257 / 131<br>(296 / 150) | 258 / 131<br>(296 / 150) |
| `mathri_rootn_in_x4` | (0, π/2] × ±{1, 2, 3, 4} | 127 / 22.3<br>(157 / 32.2) | 224 / 55.8<br>(261 / 64.8) | 224 / 55.8<br>(262 / 64.8) | 224 / 55.9<br>(261 / 64.7) |
| | All (log-uniform) | 244 / 50.6<br>(335 / 76.3) | 360 / 88.7<br>(432 / 107) | 360 / 88.7<br>(433 / 107) | 360 / 88.4<br>(433 / 107) |
| `mathri_rootn_in_x8` | (0, π/2] × ±{1, 2, 3, 4} | 183 / 21.4<br>(250 / 30.0) | 290 / 36.2<br>(367 / 45.7) | 291 / 36.0<br>(367 / 45.7) | 290 / 36.1<br>(367 / 45.6) |
| | All (log-uniform) | 461 / 55.0<br>(578 / 69.9) | 573 / 71.5<br>(702 / 87.8) | 572 / 71.5<br>(703 / 87.7) | 572 / 71.5<br>(702 / 87.7) |
| `mathri_rootnf_cr` | (0, π/2] × ±{1, 2, 3, 4} | 65.1 / 11.1<br>(75.4 / 11.8) | 177 / 176<br>(188 / 187) | 178 / 177<br>(190 / 189) | 178 / 178<br>(189 / 189) |
| | All (log-uniform) | 85.5 / 19.4<br>(92.6 / 20.1) | 203 / 202<br>(212 / 211) | 203 / 202<br>(213 / 211) | 204 / 202<br>(213 / 212) |
| `mathri_rootnf_cr_x4` | (0, π/2] × ±{1, 2, 3, 4} | 83.9 / 11.0<br>(94.5 / 13.2) | 194 / 49.4<br>(209 / 52.9) | 194 / 49.7<br>(209 / 53.0) | 195 / 49.4<br>(210 / 53.0) |
| | All (log-uniform) | 140 / 20.7<br>(146 / 22.3) | 290 / 73.4<br>(300 / 75.6) | 291 / 73.5<br>(301 / 75.9) | 292 / 73.5<br>(301 / 75.9) |
| `mathri_rootnf_cr_x8` | (0, π/2] × ±{1, 2, 3, 4} | 111 / 10.3<br>(124 / 11.7) | 250 / 29.8<br>(262 / 31.3) | 250 / 29.9<br>(263 / 31.4) | 258 / 30.9<br>(270 / 32.5) |
| | All (log-uniform) | 211 / 22.5<br>(231 / 27.3) | 459 / 56.3<br>(470 / 57.3) | 461 / 56.1<br>(471 / 57.5) | 470 / 57.1<br>(481 / 58.5) |
| `mathri_rootnf_cr_x16` | (0, π/2] × ±{1, 2, 3, 4} | 177 / 10.0<br>(193 / 10.6) | 354 / 21.8<br>(368 / 22.9) | 357 / 21.8<br>(368 / 22.6) | 366 / 22.3<br>(384 / 23.4) |
| | All (log-uniform) | 398 / 24.4<br>(414 / 24.8) | 801 / 50.4<br>(815 / 51.5) | 806 / 50.4<br>(818 / 51.4) | 812 / 51.0<br>(829 / 51.9) |
| `mathri_rootnf_p0_f64` | (0, π/2] × ±{1, 2, 3, 4} | 64.8 / 9.0<br>(72.4 / 9.8) | 142 / 142<br>(152 / 152) | 142 / 142<br>(152 / 152) | 142 / 142<br>(152 / 152) |
| | All (log-uniform) | 78.7 / 16.0<br>(89.8 / 17.5) | 154 / 153<br>(166 / 165) | 154 / 153<br>(166 / 165) | 154 / 153<br>(166 / 165) |
| `mathri_rootnf_p0_f64_x4` | (0, π/2] × ±{1, 2, 3, 4} | 82.2 / 8.8<br>(90.3 / 9.9) | 170 / 42.5<br>(180 / 46.1) | 170 / 42.5<br>(180 / 46.3) | 170 / 43.8<br>(180 / 46.2) |
| | All (log-uniform) | 123 / 17.8<br>(139 / 19.8) | 210 / 53.1<br>(229 / 57.6) | 209 / 53.0<br>(227 / 57.8) | 210 / 53.0<br>(228 / 57.6) |
| `mathri_rootnf_p0_f64_x8` | (0, π/2] × ±{1, 2, 3, 4} | 111 / 8.8<br>(122 / 9.7) | 210 / 25.0<br>(219 / 25.9) | 210 / 24.9<br>(219 / 25.9) | 209 / 25.0<br>(218 / 25.9) |
| | All (log-uniform) | 179 / 17.4<br>(202 / 19.9) | 298 / 35.9<br>(323 / 39.3) | 299 / 36.1<br>(324 / 39.3) | 299 / 35.9<br>(325 / 39.2) |
| `mathri_rootnf_p0_f64_x16` | (0, π/2] × ±{1, 2, 3, 4} | 152 / 8.3<br>(158 / 8.8) | 278 / 17.0<br>(292 / 17.5) | 277 / 16.9<br>(293 / 17.5) | 277 / 16.9<br>(292 / 17.5) |
| | All (log-uniform) | 335 / 20.4<br>(375 / 22.7) | 478 / 29.5<br>(517 / 31.8) | 479 / 29.5<br>(520 / 31.6) | 476 / 29.6<br>(516 / 31.6) |
| `mathri_rootnf_p7` | (0, π/2] × ±{1, 2, 3, 4} | 62.0 / 8.6<br>(69.3 / 9.0) | 141 / 142<br>(149 / 149) | 141 / 143<br>(150 / 149) | 141 / 143<br>(151 / 150) |
| | All (log-uniform) | 77.1 / 15.6<br>(87.6 / 16.9) | 153 / 153<br>(164 / 163) | 154 / 153<br>(164 / 163) | 153 / 153<br>(164 / 163) |
| `mathri_rootnf_p7_x4` | (0, π/2] × ±{1, 2, 3, 4} | 79.8 / 8.4<br>(87.0 / 9.3) | 165 / 41.8<br>(173 / 44.5) | 165 / 41.7<br>(173 / 44.7) | 165 / 41.7<br>(174 / 44.2) |
| | All (log-uniform) | 122 / 17.6<br>(138 / 19.4) | 209 / 52.9<br>(226 / 57.3) | 210 / 52.8<br>(226 / 57.4) | 209 / 52.8<br>(226 / 57.4) |
| `mathri_rootnf_p7_x8` | (0, π/2] × ±{1, 2, 3, 4} | 109 / 8.3<br>(116 / 9.0) | 208 / 24.6<br>(212 / 25.1) | 207 / 24.6<br>(212 / 25.1) | 207 / 24.6<br>(212 / 25.2) |
| | All (log-uniform) | 180 / 17.3<br>(200 / 18.9) | 299 / 35.9<br>(323 / 39.1) | 299 / 36.1<br>(324 / 39.1) | 299 / 35.9<br>(322 / 39.0) |
| `mathri_rootnf_p7_x16` | (0, π/2] × ±{1, 2, 3, 4} | 149 / 8.2<br>(172 / 8.8) | 275 / 17.0<br>(286 / 17.4) | 276 / 17.2<br>(286 / 17.4) | 275 / 17.0<br>(285 / 17.4) |
| | All (log-uniform) | 331 / 20.3<br>(371 / 22.6) | 478 / 29.4<br>(511 / 31.4) | 479 / 29.6<br>(511 / 31.4) | 478 / 29.4<br>(510 / 31.3) |
| `mathri_rootnf_p14` | (0, π/2] × ±{1, 2, 3, 4} | 79.0 / 9.5<br>(102 / 13.0) | 156 / 155<br>(180 / 180) | 156 / 156<br>(180 / 180) | 156 / 156<br>(178 / 180) |
| | All (log-uniform) | 89.7 / 16.3<br>(112 / 17.8) | 162 / 162<br>(185 / 185) | 162 / 162<br>(186 / 185) | 162 / 161<br>(186 / 185) |
| `mathri_rootnf_p14_x4` | (0, π/2] × ±{1, 2, 3, 4} | 69.4 / 6.4<br>(90.1 / 7.7) | 160 / 40.5<br>(181 / 46.1) | 159 / 40.4<br>(181 / 46.2) | 159 / 40.4<br>(181 / 46.1) |
| | All (log-uniform) | 110 / 15.6<br>(134 / 16.7) | 201 / 50.6<br>(222 / 56.0) | 201 / 50.5<br>(221 / 55.9) | 200 / 50.3<br>(222 / 55.9) |
| `mathri_rootnf_p14_x8` | (0, π/2] × ±{1, 2, 3, 4} | 95.7 / 6.7<br>(119 / 7.8) | 204 / 24.5<br>(220 / 26.4) | 204 / 24.4<br>(220 / 26.4) | 203 / 24.6<br>(219 / 26.4) |
| | All (log-uniform) | 157 / 14.8<br>(180 / 16.0) | 283 / 34.0<br>(309 / 37.4) | 284 / 34.3<br>(309 / 37.3) | 284 / 34.2<br>(309 / 37.4) |
| `mathri_rootnf_p14_x16` | (0, π/2] × ±{1, 2, 3, 4} | 125 / 6.2<br>(145 / 7.1) | 254 / 16.1<br>(271 / 16.7) | 253 / 16.1<br>(270 / 16.7) | 253 / 16.2<br>(270 / 16.8) |
| | All (log-uniform) | 286 / 17.1<br>(326 / 18.9) | 418 / 26.3<br>(455 / 28.4) | 418 / 26.2<br>(455 / 28.2) | 419 / 26.3<br>(457 / 28.4) |
| `mathri_rootnf_p14_f64` | (0, π/2] × ±{1, 2, 3, 4} | 61.3 / 8.2<br>(67.5 / 8.5) | 145 / 144<br>(148 / 149) | 145 / 144<br>(148 / 149) | 145 / 144<br>(148 / 149) |
| | All (log-uniform) | 76.3 / 15.4<br>(86.0 / 16.6) | 156 / 155<br>(164 / 163) | 156 / 155<br>(164 / 163) | 156 / 155<br>(164 / 163) |
| `mathri_rootnf_in` | (0, π/2] × ±{1, 2, 3, 4} | 67.1 / 14.4<br>(76.5 / 15.0) | 154 / 153<br>(165 / 165) | 154 / 154<br>(164 / 165) | 154 / 154<br>(165 / 165) |
| | All (log-uniform) | 103 / 60.5<br>(111 / 64.8) | 177 / 178<br>(187 / 189) | 177 / 181<br>(187 / 189) | 177 / 180<br>(187 / 189) |
| `mathri_rootnf_in_x4` | (0, π/2] × ±{1, 2, 3, 4} | 89.7 / 13.6<br>(102 / 15.2) | 192 / 48.3<br>(206 / 52.2) | 191 / 48.3<br>(207 / 52.2) | 192 / 48.2<br>(207 / 52.1) |
| | All (log-uniform) | 192 / 41.6<br>(200 / 43.1) | 288 / 72.9<br>(297 / 75.1) | 288 / 72.8<br>(297 / 75.0) | 288 / 72.8<br>(297 / 75.1) |
| `mathri_rootnf_in_x8` | (0, π/2] × ±{1, 2, 3, 4} | 124 / 12.6<br>(137 / 13.6) | 224 / 28.0<br>(236 / 29.3) | 225 / 28.0<br>(237 / 29.1) | 225 / 28.1<br>(236 / 29.3) |
| | All (log-uniform) | 343 / 41.4<br>(353 / 42.6) | 434 / 53.9<br>(445 / 55.4) | 434 / 54.0<br>(446 / 55.4) | 435 / 54.0<br>(445 / 55.5) |
| `mathri_rootnf_in_x16` | (0, π/2] × ±{1, 2, 3, 4} | 208 / 12.2<br>(221 / 13.1) | 326 / 20.3<br>(344 / 21.5) | 325 / 20.4<br>(348 / 21.2) | 326 / 20.5<br>(346 / 21.2) |
| | All (log-uniform) | 649 / 40.6<br>(670 / 41.8) | 779 / 49.2<br>(801 / 50.4) | 777 / 48.9<br>(797 / 50.2) | 781 / 49.2<br>(800 / 50.4) |

Before the short cut for `n = 1`, `mathri_rootnf_in` took 336 / 297 cycles on these inputs, and `mathri_rootnf_cr` about 430 outside round-to-nearest, because every call with `n = 1` took the comparison of the decoding step (about 400 ns).

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the table above**, what each public name ran before the programs of [Programs](#programs) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of three runs. The clock drifted by up to 25% between runs, so compare within a row.

| Function | before | now | `_x4` before | `_x4` now |
|---|---|---|---|---|
| `mathri_rootn_p25` | 23.0 / 8.54 | 14.3 / 4.05 | 57.5 / 11.3 | 26.2 / 3.92 |
| `mathri_rootn_p12` | 23.0 / 8.54 | 16.4 / 4.32 | 57.5 / 11.3 | 27.2 / 4.01 |
| `mathri_rootn_p0` | 30.9 / 15.2 | 18.8 / 6.12 | 94.4 / 20.5 | 33.1 / 6.24 |
| `mathri_rootn_cr` | 26.6 / 16.1 | 19.4 / 7.93 | 94.0 / 20.8 | 32.6 / 7.08 |
| `mathri_rootn_in` | 29.5 / 18.4 | 19.3 / 9.43 | 104.8 / 22.9 | 38.2 / 7.74 |

| Function | before | now | `_x8` before | `_x8` now |
|---|---|---|---|---|
| `mathri_rootnf_p14` | 19.1 / 5.41 | 14.6 / 3.51 | unchanged | |
| `mathri_rootnf_p7` | 19.1 / 5.41 | 15.4 / 3.63 | 39.4 / 3.82 | 32.0 / 3.21 |
| `mathri_rootnf_p0` | 19.1 / 5.41 | 15.8 / 4.05 | 39.4 / 3.82 | 32.2 / 3.27 |
| `mathri_rootnf_cr` | 27.2 / 10.4 | 17.4 / 5.09 | 48.6 / 5.29 | 35.0 / 3.96 |
| `mathri_rootnf_in` | 29.8 / 20.7 | 16.0 / 6.18 | 60.5 / 6.69 | 41.8 / 4.85 |

## What is proved

`Mathri/Rootn/Spec.lean`. The real value is `rootR x n`: `x^(1/n)` (`Real.rpow`) for `x > 0`, and
the real odd root `-|x|^(1/n)` for `x < 0` and `n` odd. On the domain (finite `x ≠ 0`, `n ≠ 0`,
`x > 0` or `n` odd: `RootnDom32`, `RootnDom64`) a `_pN` program is within `2^p` ulp of `rootR x n`,
or returns `±∞` where a value within `2^p` ulp lies beyond the largest finite value. That happens
only for `n = -1` and the least subnormals. Every other input gets the value Annex F gives, with a
NaN for `n = 0` (`RootnEnds32`, `RootnEnds64`):
- zeros give `±∞` for odd `n < 0`, `+∞` for even `n < 0`, `+0` for even `n > 0`, and `±0` for odd
  `n > 0`;
- `±∞` gives `x` for `n > 0` and the zero of its sign for `n < 0`;
- `x < 0` with `n` even, `-∞` included, gives a NaN.

The binary64 `mathri_rootn_cr` is `x^(1/n)` correctly rounded to nearest-even on the domain, with
the same special values, and `mathri_rootn_in` a strict enclosure of it (`RootnSpec64CR`,
`RootnSpec64In`). No search of the hardest cases of a binary64 `x^(1/n)` exists, and no axiom is
assumed: both may fail. They say that a run that does not fail is correctly rounded (resp.
encloses the root), and that no run with `-4 ≤ n ≤ 4` fails (`RootnNF64`)
([binary64 `_cr` and `_in`](#binary64-_cr-and-_in)).

## Programs

Every tier is the kernel of a power on the exponent `1/n`, in front of a whole certified program that it calls cold, on a positive normal `x ≠ 1` and `n ≠ 0` (`|n| ≤ 2^53` in binary64; the binary32 kernels leave room for the rounding of a larger `n`):

- **binary32** (`Mathri/Rootn/F32/FastFns.lean`, instances in `FastInst.lean`): `cr`, `in`, `p0`, `p7` and `p14` on the kernel of `powf_cr`, with the ends and polynomials of [powf.md](powf.md#one-kernel) and `y = RN(1/n)` in binary64. The division does not wait for the logarithm. `rootnf_in` answers `n = 1` first. The SPMD versions of `p14` keep the program below.
- **binary64** (`Mathri/Rootn/F64/FsRed.lean`, `LiteRed.lean`, instances in `FsInst.lean`, `P12/LiteInst.lean`, `P25/Inst.lean`): the kernels of `pow` ([pow.md](pow.md#programs-with-fma)) with `y = RN(1/n)`. For `cr`, `in` and `p0` the residual `ρ = 1 - n·y`, exact by FMA, is added back into the low part of the logarithm as `ρ·log2 x`, so nothing divides a double-double; `p12` and `p25` go without it. `rootn_in` answers `n = 1` first.

Without FMA the kernels are the FMA-free ones of [powf.md](powf.md#without-fma) and [pow.md](pow.md#without-fma) (`Mathri/Rootn/F32/NoFma.lean`, `Mathri/Rootn/F64/NoFma.lean`), with the same promises: `ρ` comes from Dekker's product, `(1 - n·y) - (n·y - RN(n·y))` with `1 - RN(n·y)` exact (`rhoF`, `rho_spec` in `FsRed.lean`), and `rootn_p12` takes `|t| < 640` instead of 768.

The programs behind them run the powers' cores on the exponent `1/n` as well.

**binary32** (`Mathri/Rootn/F32`): the core of `powf` (`pqMag` with FMA, `pwMag` without) on
`yd = 1.0/(double)n`.
- The division does not wait for the logarithm, so it adds no latency.
- `|yd - 1/n| ≤ 2^-51` relatively and `|log2|x|| ≤ 150`, so `|x|^yd` is within `2^-42` of
  `|x|^(1/n)`. This is well inside the core's budget (`rootWord_p0` in `P0/Mag.lean`).
- The shell (`rootnfG`, `Shell.lean`) handles the special values and the sign.
- A fast-path guard sends positive finite `x` straight to the core. `n = 0` takes a branch that
  raises invalid.

**binary64** (`Mathri/Rootn/F64`): the core of `pown` (`Mathri.Pow.pnMag`: the double-double
`log2` kernel of `log2_cr`, the power of two of `pow`).
- The product `n·log2|x|` is replaced by a quotient, with `hn + ln ≈ log2|x|` and `n = nh + nl`
  (`nh = RN(n)`, `nl` exact):

      th = hn/nh,  p = th·nh,  e = th·nh - p (FMA, or Dekker's product without FMA)
      tl = (((hn - p) - e) + (ln - th·nl))/nh

- `th + tl` is within `37·2^-69·|X| + 2^-78` of `X = log2|x|/n`, and `|tl| < 2^-40` (`rt_t` in
  `Core.lean`). The error of the remainder is absolute: the roundings of the remainder are
  `2^-104`-relative to `hn`, and `nl ≠ 0` only when `|nh| ≥ 2^53` (`pnNl_cases`).
- `|X| ≤ 1074`, so `pown`'s power of two (`pd_main`) gives `2^X` within an ulp, or `+∞` from
  `X ≥ 1024` (`n = -1` only).
- `rootn_p0` runs the shell around the core `rootn_core` (`rootn_core_nofma` without FMA).

All four programs (two formats, with and without FMA) are proved with no axiom.

### `_p14` (binary32, SPMD)

**`rootnf_p14`** (`Mathri/Rootn/F32/P14`, with FMA and, in `P14/NoFma.lean`, without): within
`2^14` ulp, with no axiom, all in binary32 on the fast path. The core plugs into the same shell as
`p0` (`rootnfQGN`):

    t = RN(RN(1/RN((float)n)) · log2|x|)       log2 from `powf_p14`'s kernel (`lp32Fast`; FMA-free: `lgM`)
    |t| < 125          → 2^t by `exp2f_p6`'s polynomial (`Mathri.Exp2.e2pFast`)
    otherwise          → `p0`'s core, as a cold call

- The error is a few roundings of `t` times `|t| ≤ 125`: `pz_fastR` (`Mathri/Pow/F32/PnSpecR.lean`)
  is the real-level lemma, `pzBoundT14` (`PnBoundT.lean`) the bound that the fast path's test
  guarantees. `PnErr.lean`'s `pz_real` takes the exponent's error `tau` as a parameter, so that
  `powf` and `rootnf` share it.
- It replaces `p0`'s binary64 chain by one binary32 logarithm, one division and one multiplication.
  That pays in the SPMD versions (throughput about twice `p0`'s), not in the scalar latency, which is a
  few percent above `p0`'s: the ladders therefore run it in the SPMD versions alone (`rungAt (.p 14)`).

## Correct rounding (binary32)

`mathri_rootnf_cr` (`Mathri/Rootn/F32/CR`) runs the core of `powf_cr` (`Mathri.Pow.pwMag`, `E`
within `2^-41` of `|x|^yd`) on `yd = 1.0/(double)n`, so `E` is within `2^-40·R` of `R = |x|^(1/n)`.
The tail is Ziv's test:

    lo = RN32(E·(1 - 2^-39)),  hi = RN32(E·(1 + 2^-39))      (products in binary64)
    lo = hi        → RN(R)
    otherwise      → the cold decoding step on c = lo

The decoding step (`rtDec_spec`):
- For `|n| ≥ 2^32` it returns `1`: `R` is within `2^-25.2` of `1`.
- Otherwise it compares `log2|x|` with `n·log2 M`, for the midpoint `M` above `c`
  (`rtCmp`), and returns `c` or `c + 1`.
- The axiom puts `R` at least `2^-100·R` from `M`, so `log2|x| - n·log2 M` is at least about
  `2^-100` in magnitude.

The comparison is not done in floating point. It reuses the accurate path of `powf_cr`
(`Mathri.Pow.gPowf`, up to its `Y`): `Y(x, 1) ≈ (log2|x| + 2048)·2^128` and
`Y(M, n) ≈ (n·log2 M + 2048)·2^128`, in fixed point with 128 fraction bits, held in five 32-bit
limbs (160 bits). It then compares them with a margin of `2^24` units, that is `2^-104`.
- That precision is what the axiom needs. The two sides are up to about `150` in magnitude and must
  be separated to about `2^-100`, which takes more than 108 significant bits; a double-double
  carries 106, before its own rounding errors.
- The cost: each `Y` is a cold straight-line C function (`rootnf_y`, 316 multiplications of
  32-bit limbs), called twice per comparison, about 1,700 cycles in all.
- The decoding step is rare in `rootnf_cr`. There Ziv's test fails only within about `2^-39` of a
  midpoint, and an exact root lies on a float, so its `lo` and `hi` agree.
- `rootnf_in` must also know whether `R` is exact: an exact `R` gives `[R, R]`, any other the two
  floats around it. Every exact root (`n = 1`, or `x = m^n` for a float `m`) therefore went through
  the comparison, before the short cut for `n = 1` (see the directed rounding section).

The axiom `Mathri.TMD.rootnf_tmd` (`Mathri/Rootn/F32/CR/TMD.lean`) is decided by
`tools/tmd_rootnf.c`:
- It runs over every binary32 midpoint `m` and both signs of `n`, while `m^n` stays in
  `[2^-150, 2^128]`: 107,410,488,974 pairs, with the largest `|n|` 3,488,723,938.
- For `|n| ≥ 2^32` no axiom is needed: the root rounds to `1`.
- Of the pairs, 35,595,138 were checked with MPFR. None is within `2^-100`; the closest is
  `2^-88.06`.
- It takes about 14 minutes on 3 threads.

### Directed rounding: `mathri_rootnf_in`

In the directed modes `mathri_rootnf_cr` takes the ends of `mathri_rootnf_in`, a strict enclosure
`[lo, hi]` of `x^(1/n)` (`RootnSpec32In`, `Mathri.Dir32N`), as `pownf_cr` does. `rootnf_in` runs the
same core with an enclosing tail (`rfTailIn_spec`), on `g = RN32(E)`:

    E ≥ 2^128 - 2^103          → [max, +∞]
    g < E·(1 - 2^-39)          → [g, g⁺]
    E·(1 + 2^-39) < g          → [g⁻, g]
    otherwise                  → the cold decoding step on g

- `g` is the binary32 nearest `E`, so the next one beyond `R` on the far side is farther from `E`
  than `g`. That puts it beyond `R`.
- The decoding step (`rfDecIn_spec`) compares `log2|x|` with `n·log2 g`. It returns `[g, g]` when
  they are equal (`R = g`, as for `8^(1/3)`), else `[g, g⁺]` or `[g⁻, g]`.
- `g` is within `2^-38·R` of `R`, and binary32 values are at least `2^-24` apart relatively
  (`Mathri.F32.gap`), so `R` lies before the next binary32 on its side.
- For `|n| ≥ 2^32`: `[1, 1]` for `|x| = 1`, else `[1, 1⁺]` or `[1⁻, 1]`, by the side of `1` that
  `|x|` and the sign of `n` give.
- For `n = 1` the core returns `[|x|, |x|]` at once (`rfOne_in`). Every root there is exact, so
  the tail would otherwise hand every call to the decoding step and its comparison. Other exact
  roots (`x = m^n`) still take that path; they are rare.

The axiom `Mathri.TMD.rootnf_in_tmd` (`Mathri/Rootn/F32/IN/TMD.lean`) is `rootnf_tmd` with binary32
values in place of the midpoints: every binary32 is `x^(1/n)` or more than `2^-100·x^(1/n)` from
it. `tools/tmd_rootnf.c in` decides it:
- 98,548,800,047 pairs.
- 12,142,435 were checked with MPFR, of which 278,813 are exact.
- None of the others is within `2^-100`; the closest is `2^-88.59`, at `x = 0x1.ae6b22p-52`,
  `n = 595995026`.
- It takes about 15 minutes on 3 threads.

These `_cr` and `_in` programs are those behind the kernel, with FMA and without.

## binary64 `_cr` and `_in`

The programs behind the kernels, `rootn_cr` (`Mathri/Rootn/F64/CR`) and `rootn_in` (`Mathri/Rootn/F64/IN`), run the
shell of `rootn_p0` around cores of three tiers, on the word of `|x|` and `n`. `n = 1` returns `|x|`
at once (`[|x|, |x|]`). Every tier is proved with no axiom, so the programs are
(`Mathri.Rootn.F64.CR.Inst.rootn_cr`, `Mathri.Rootn.F64.IN.Inst.rootn_in`, and `rootn_crNoFma`,
`rootn_inNoFma`).

**The fast path** takes `th`, `tl` as `rootn_p0` does (`th + tl ≈ log2|x|/n`), then `pow_cr`'s
steps from there on ([pow.md](pow.md#correct-rounding)): the overflow and underflow tests, the power
of two and Ziv's test (`_in`: `pow_in`'s test and cell), on weaker error bounds that the
quotient's satisfy (`Mathri.Pow.pcBody_crB`, `pcBodyIn_inB`).

**The mid path** (`Mathri/Rootn/F64/CR/AccMid.lean`, `rootn_mid`, cold), for `|n| < 2^53`:

    (Lh, Ll) = ddLog2(x)                 log2|x| as a double-double (Mathri.Log2.ddLog2),
                                         within |L|·2^-100 + 2^-94
    (Xh, Xl) = (Lh, Ll)/n                the remainder of the division exact, by FMA
    w        = (|Xh|·2^-98 + 2^-94/|n|)·ln 2⁺ + 2^-93
    2^(Xh + Xl) rounded with width w     (Mathri.Exp2.ddRoundW, ddRoundInW)

`ddExp2` is within `(127/128)·2^-93` relatively (`Mathri.Exp2.ddExp2_spec`), and where `ddRoundW`
decides, its word is `RN(2^X)` (`ddRound_spec`; `ddRoundIn_spec` for the cell). The kernels are
those of `compoundn` and `pow` (`Mathri/Log2/F64/Dd`, `Mathri/Exp2/F64/Dd`, `Mathri/F64/Dd`): the
reductions and tables of the fast paths of `log2` and `exp2`, with double-double Horner steps and
the coefficients of `tools/gen_dd64.py`.

**The integer path** (`Mathri/Rootn/F64/CR/Acc.lean`), where the mid path does not decide: `pow`'s
accurate logarithm and exponential in fixed point, with `log2|x|/n` through a 9-limb reciprocal of
`|n|` by three Newton steps (`rcp_spec`). Its exponent is within 3 units of `2^-256`, and the word
is `RN` of the root unless the root lies within `2^-248` of a midpoint (`rtAcc_spec`). No root of
a binary64 with `n ≠ 1` is a midpoint (`rt_noMid_ne`), so `rootn_cr` fails on an undecided word,
reporting `x` and `n`. `rootn_in` gets either a cell or a binary64 `z` within `2^-248` of the root,
and decides `z^n = |x|` with integers (`pow_eq`, `Mathri/Rootn/F64/IN/PowEq.lean`): `[z, z]` if it
holds, a failure otherwise.

No run with `-4 ≤ n ≤ 4` fails:

- `n = ±2, ±3, -1, 4`: a root within `2^-248` of a 54-bit number is that number, by Liouville's
  bound (`rt_far54`, `Mathri/Rootn/F64/CR/Far.lean`);
- `n = -4`, which that bound does not reach: on an undecided word, `a·m^4` is compared with `1`
  exactly (`a = |x|`, `m` the midpoint, or the `z` of `rootn_in`;
  `rootn_side4`, `Acc4.lean`, `Side4.lean`);
- `n = 1`: exact.

For other `n` a run fails only where the root is within `2^-248` of a midpoint (`rootn_in`: of a
binary64 that it is not). No such input is known.

The fast path leaves about 1.3% of the calls with `|log2|x|| ≤ 64`, `2 ≤ |n| ≤ 10` to the mid path,
and 16% over all binary64 `x`; the mid path leaves about `2^-45` and `2^-40` of all calls to the
integer path (measured on a C prototype).

**Without FMA** the mid path is a program of its own (`AccMidNF.lean`, `rootn_mid_nofma`): the exact
products by Dekker's product and the other FMAs as a product and a sum, within the same bounds
(`ddLog2N`, `ddExp2N`). The fast path is that of the FMA-free `pow`, and the integer path is shared.

**Directed modes.** In round-down, round-up and round-toward-zero `mathri_rootn_cr` returns the end
of `mathri_rootn_in` the mode selects (`Mathri.Dir64N`, `Mathri.Registry.dirs64N`), or aborts where
that fails. The overflow flag is raised for `n = -1` and `|x| ≤ 2^-1024`
(`Mathri.Emit.Library.dirOverflow`).

## Tests

- `tests/random_rootn.c` (binary32), and `tests/random_rootn64.c` for binary64: against MPFR's
  `mpfr_rootn_si` on random pairs, on `x` near `±1` with large `n`, and on `x = m^n` for midpoints
  and representable `m` (the hardest cases).
- `tests/flags_sample.c` with `-DROOTN`: the flags, where a subnormal result is exact for `n = 1`,
  and for `n = -1` when `x·y = 1`.
- The programs on the powers' kernels, on the C of the emitter compiled for x86-64 with FMA: `cr` and
  `in` equal bit for bit to the programs behind them on 12,000,000 adversarial pairs each in binary64
  and 4,500,000 in binary32, special values included; against MPFR, `rootn_p0` within 0.501 ulp,
  `rootn_p12` within `2^10.2` and `rootn_p25` within `2^20`, `rootnf_p0_f64` within 0.513, `rootnf_p7` and
  `rootnf_p14_f64` within 62. The SPMD versions return the scalar bits; all pass `tests/rmode.c`. `cr` passes
  `tests/flags_sample.c`; `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel
  takes as beyond the range, which only `cr` promises. The FMA-free programs passed the same tests (compiled for
  x86-64-v2), and `cr` in the directed modes as well (`-DMATHRI_TEST_DIR`).
