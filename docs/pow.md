# `mathri_pow_*`, `mathri_pown_*`, `mathri_powr_*`: binary64 powers

`pow(x, y)`, `pown(x, n)` and `powr(x, y)` of C23 (F.10.4.5–F.10.4.7). `mathri_pow_cr`, `mathri_pown_cr` and `mathri_powr_cr` are correctly rounded; `mathri_pow_p0`, `mathri_pown_p0` and `mathri_powr_p0` are within an ulp. All three may fail where the exponent is not an integer from -180 to 13113 ([The axiom](#the-axiom)), as may their interval versions. `mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` are their interval versions, which `mathri_pow_cr` and `mathri_powr_cr` run in the directed rounding modes ([The interval versions and the directed modes](#the-interval-versions-and-the-directed-modes)). The programs use FMA; without it each runs its own FMA-free program ([Without FMA](#without-fma)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `pow` | (0, π/2] × [-4, 4] | 90.5 / 31.9 | 90.4 / 32.2 | 90.5 / 32.4 | 90.5 / 32.3 |
| | All (log-uniform) | 53.7 / 51.6 | 54.0 / 51.7 | 54.4 / 52.4 | 54.0 / 52.2 |
| glibc `pow` | (0, π/2] × [-4, 4] | 79.8 / 14.8 | 79.7 / 14.8 | 79.8 / 14.7 | 79.6 / 14.8 |
| | All (log-uniform) | 40.9 / 38.9 | 40.1 / 37.0 | 39.7 / 36.4 | 39.7 / 36.6 |
| musl `pow` | (0, π/2] × [-4, 4] | 88.4 / 18.6 | 88.2 / 18.8 | 88.1 / 18.8 | 88.1 / 18.7 |
| | All (log-uniform) | 40.1 / 36.2 | 40.7 / 36.9 | 40.9 / 37.4 | 40.7 / 37.0 |
| LLVM-libc `pow` | (0, π/2] × [-4, 4] | 80.3 / 18.7 | 80.3 / 18.7 | 80.4 / 18.7 | 80.2 / 18.7 |
| | All (log-uniform) | 94.9 / 53.3 | 94.9 / 53.6 | 94.8 / 54.0 | 94.8 / 53.6 |
| CORE-MATH `pow` | (0, π/2] × [-4, 4] | 109 / 60.4 | 108 / 61.5 | 109 / 62.1 | 108 / 61.7 |
| | All (log-uniform) | 162 / 141 | 1095 / 1087 | 1095 / 1088 | 1093 / 1087 |
| `mathri_pow_cr` | (0, π/2] × [-4, 4] | 63.9 / 15.2<br>(101 / 30.9) | 179 / 178<br>(212 / 214) | 181 / 180<br>(212 / 217) | 179 / 180<br>(210 / 215) |
| | All (log-uniform) | 43.8 / 41.2<br>(42.5 / 38.2) | 165 / 166<br>(168 / 168) | 167 / 167<br>(168 / 168) | 164 / 166<br>(166 / 167) |
| `mathri_pow_cr_x2` | (0, π/2] × [-4, 4] | 87.8 / 19.3<br>(110 / 28.6) | 198 / 102<br>(217 / 110) | 200 / 102<br>(216 / 110) | 200 / 102<br>(217 / 110) |
| | All (log-uniform) | 92.9 / 43.9<br>(91.2 / 42.1) | 194 / 97.9<br>(197 / 99.7) | 195 / 98.4<br>(197 / 99.9) | 196 / 98.5<br>(198 / 100) |
| `mathri_pow_cr_x4` | (0, π/2] × [-4, 4] | 116 / 18.4<br>(151 / 28.0) | 248 / 59.6<br>(285 / 69.2) | 249 / 59.9<br>(285 / 69.4) | 259 / 61.6<br>(295 / 70.4) |
| | All (log-uniform) | 191 / 45.4<br>(186 / 44.5) | 303 / 73.2<br>(313 / 75.4) | 304 / 73.8<br>(313 / 75.4) | 316 / 76.0<br>(322 / 77.0) |
| `mathri_pow_cr_x8` | (0, π/2] × [-4, 4] | 147 / 17.6<br>(221 / 25.8) | 311 / 38.4<br>(376 / 46.5) | 311 / 38.2<br>(378 / 46.2) | 326 / 39.9<br>(390 / 47.9) |
| | All (log-uniform) | 392 / 48.5<br>(386 / 48.3) | 512 / 64.1<br>(534 / 66.2) | 514 / 64.2<br>(538 / 66.8) | 523 / 64.8<br>(549 / 68.1) |
| `mathri_pow_p0` | (0, π/2] × [-4, 4] | 63.6 / 12.6<br>(94.2 / 23.4) | 147 / 147<br>(176 / 181) | 147 / 148<br>(176 / 180) | 147 / 148<br>(177 / 179) |
| | All (log-uniform) | 36.9 / 35.8<br>(36.4 / 35.0) | 122 / 121<br>(124 / 123) | 122 / 121<br>(123 / 123) | 122 / 121<br>(123 / 122) |
| `mathri_pow_p0_x2` | (0, π/2] × [-4, 4] | 83.7 / 15.5<br>(98.7 / 22.5) | 168 / 85.0<br>(184 / 93.3) | 169 / 84.8<br>(184 / 92.5) | 168 / 85.0<br>(182 / 93.3) |
| | All (log-uniform) | 92.7 / 43.9<br>(93.6 / 44.2) | 182 / 91.1<br>(183 / 92.5) | 183 / 91.7<br>(183 / 92.0) | 182 / 91.2<br>(184 / 91.7) |
| `mathri_pow_p0_x4` | (0, π/2] × [-4, 4] | 111 / 15.7<br>(132 / 21.3) | 206 / 49.2<br>(227 / 55.9) | 206 / 49.6<br>(227 / 55.5) | 206 / 49.4<br>(227 / 55.5) |
| | All (log-uniform) | 192 / 45.9<br>(195 / 46.6) | 293 / 69.7<br>(297 / 70.9) | 293 / 69.8<br>(296 / 70.5) | 292 / 69.7<br>(296 / 70.2) |
| `mathri_pow_p0_x8` | (0, π/2] × [-4, 4] | 141 / 15.2<br>(188 / 19.9) | 263 / 32.2<br>(308 / 38.3) | 263 / 32.3<br>(306 / 38.0) | 263 / 32.2<br>(307 / 38.0) |
| | All (log-uniform) | 385 / 48.0<br>(392 / 48.9) | 501 / 62.3<br>(508 / 63.5) | 500 / 62.2<br>(508 / 63.3) | 501 / 62.2<br>(507 / 63.2) |
| `mathri_pow_p12` | (0, π/2] × [-4, 4] | 63.1 / 10.0<br>(77.0 / 11.9) | 146 / 145<br>(163 / 164) | 147 / 145<br>(162 / 164) | 145 / 147<br>(162 / 163) |
| | All (log-uniform) | 36.7 / 35.7<br>(36.3 / 35.0) | 122 / 121<br>(124 / 123) | 122 / 122<br>(123 / 122) | 123 / 122<br>(123 / 122) |
| `mathri_pow_p12_x2` | (0, π/2] × [-4, 4] | 80.5 / 11.5<br>(92.5 / 14.3) | 167 / 84.7<br>(180 / 89.7) | 168 / 84.6<br>(178 / 89.6) | 168 / 84.6<br>(177 / 89.4) |
| | All (log-uniform) | 92.3 / 43.6<br>(92.7 / 43.6) | 180 / 90.5<br>(181 / 91.4) | 180 / 90.8<br>(182 / 91.1) | 178 / 90.3<br>(180 / 90.7) |
| `mathri_pow_p12_x4` | (0, π/2] × [-4, 4] | 104 / 12.0<br>(118 / 14.8) | 196 / 47.6<br>(216 / 52.3) | 197 / 47.6<br>(216 / 52.0) | 197 / 47.7<br>(214 / 51.8) |
| | All (log-uniform) | 188 / 44.6<br>(188 / 44.5) | 286 / 68.2<br>(288 / 68.7) | 287 / 68.3<br>(289 / 69.0) | 287 / 68.4<br>(289 / 68.4) |
| `mathri_pow_p12_x8` | (0, π/2] × [-4, 4] | 112 / 11.0<br>(131 / 12.8) | 228 / 27.3<br>(242 / 29.5) | 227 / 27.4<br>(242 / 29.3) | 227 / 27.3<br>(241 / 29.3) |
| | All (log-uniform) | 373 / 46.4<br>(372 / 46.3) | 486 / 59.7<br>(485 / 60.1) | 485 / 60.1<br>(484 / 59.9) | 486 / 59.9<br>(484 / 59.8) |
| `mathri_pow_p25` | (0, π/2] × [-4, 4] | 59.8 / 8.6<br>(70.8 / 10.2) | 144 / 143<br>(154 / 156) | 144 / 144<br>(154 / 156) | 144 / 144<br>(155 / 155) |
| | All (log-uniform) | 36.3 / 35.3<br>(36.0 / 34.7) | 122 / 121<br>(123 / 123) | 122 / 121<br>(123 / 122) | 123 / 121<br>(123 / 122) |
| `mathri_pow_p25_x2` | (0, π/2] × [-4, 4] | 77.6 / 10.7<br>(87.4 / 12.6) | 164 / 82.0<br>(174 / 87.2) | 164 / 82.4<br>(173 / 87.1) | 165 / 82.5<br>(172 / 86.7) |
| | All (log-uniform) | 91.6 / 43.2<br>(92.0 / 43.0) | 180 / 90.4<br>(183 / 91.4) | 182 / 90.7<br>(182 / 91.0) | 181 / 90.7<br>(180 / 90.8) |
| `mathri_pow_p25_x4` | (0, π/2] × [-4, 4] | 100 / 11.0<br>(113 / 13.0) | 199 / 48.0<br>(212 / 51.6) | 199 / 47.8<br>(211 / 51.2) | 198 / 48.4<br>(211 / 51.1) |
| | All (log-uniform) | 187 / 44.5<br>(187 / 44.2) | 286 / 67.9<br>(287 / 68.5) | 285 / 68.2<br>(287 / 68.2) | 286 / 68.0<br>(288 / 68.0) |
| `mathri_pow_p25_x8` | (0, π/2] × [-4, 4] | 110 / 9.9<br>(122 / 11.6) | 223 / 26.6<br>(232 / 28.3) | 224 / 26.8<br>(232 / 28.2) | 223 / 26.8<br>(231 / 28.0) |
| | All (log-uniform) | 371 / 46.0<br>(372 / 46.5) | 483 / 59.2<br>(487 / 60.2) | 485 / 59.5<br>(487 / 60.1) | 483 / 59.6<br>(486 / 60.2) |
| `mathri_pow_in` | (0, π/2] × [-4, 4] | 70.8 / 18.9<br>(102 / 33.1) | 155 / 161<br>(190 / 191) | 159 / 161<br>(190 / 193) | 158 / 161<br>(189 / 192) |
| | All (log-uniform) | 38.2 / 32.9<br>(39.0 / 32.9) | 129 / 130<br>(131 / 131) | 129 / 130<br>(130 / 132) | 129 / 130<br>(130 / 132) |
| `mathri_pow_in_x2` | (0, π/2] × [-4, 4] | 93.3 / 22.2<br>(113 / 30.7) | 195 / 100<br>(213 / 108) | 196 / 101<br>(213 / 108) | 196 / 101<br>(211 / 108) |
| | All (log-uniform) | 98.4 / 46.0<br>(101 / 46.6) | 189 / 96.0<br>(193 / 97.9) | 189 / 96.5<br>(192 / 97.5) | 189 / 96.0<br>(191 / 97.0) |
| `mathri_pow_in_x4` | (0, π/2] × [-4, 4] | 122 / 20.7<br>(155 / 30.1) | 226 / 57.0<br>(255 / 65.1) | 226 / 57.3<br>(256 / 65.2) | 226 / 57.2<br>(255 / 64.8) |
| | All (log-uniform) | 193 / 46.0<br>(199 / 47.4) | 288 / 71.2<br>(291 / 72.1) | 288 / 71.4<br>(291 / 72.3) | 285 / 70.3<br>(290 / 71.5) |
| `mathri_pow_in_x8` | (0, π/2] × [-4, 4] | 170 / 20.4<br>(234 / 27.4) | 292 / 35.8<br>(352 / 43.4) | 292 / 35.9<br>(352 / 43.3) | 292 / 35.9<br>(351 / 43.1) |
| | All (log-uniform) | 390 / 48.9<br>(397 / 49.9) | 483 / 59.9<br>(503 / 62.8) | 484 / 60.2<br>(503 / 62.3) | 489 / 60.8<br>(509 / 63.3) |
| GSL `gsl_pow_int` | (0, π/2] × {-4, …, 4} | 23.8 / 27.2 | 23.8 / 27.1 | 23.7 / 27.1 | 23.9 / 27.0 |
| `mathri_pown_cr` | (0, π/2] × {-4, …, 4} | 42.6 / 16.6<br>(74.4 / 28.2) | 168 / 168<br>(191 / 193) | 168 / 168<br>(193 / 194) | 168 / 168<br>(192 / 194) |
| | All (log-uniform) | 92.8 / 88.8<br>(82.3 / 77.7) | 213 / 211<br>(239 / 238) | 214 / 212<br>(240 / 239) | 216 / 215<br>(242 / 241) |
| `mathri_pown_cr_x2` | (0, π/2] × {-4, …, 4} | 87.3 / 19.6<br>(110 / 28.6) | 210 / 105<br>(226 / 114) | 212 / 105<br>(230 / 114) | 212 / 107<br>(230 / 115) |
| | All (log-uniform) | 162 / 75.3<br>(187 / 88.5) | 272 / 136<br>(303 / 152) | 272 / 136<br>(303 / 152) | 274 / 137<br>(304 / 152) |
| `mathri_pown_cr_x4` | (0, π/2] × {-4, …, 4} | 115 / 18.1<br>(151 / 27.4) | 264 / 63.3<br>(292 / 70.7) | 265 / 63.5<br>(294 / 71.1) | 277 / 65.3<br>(304 / 72.9) |
| | All (log-uniform) | 290 / 69.1<br>(344 / 82.9) | 419 / 102<br>(478 / 117) | 420 / 102<br>(479 / 117) | 430 / 104<br>(489 / 119) |
| `mathri_pown_cr_x8` | (0, π/2] × {-4, …, 4} | 152 / 17.6<br>(222 / 25.2) | 327 / 39.8<br>(396 / 48.7) | 329 / 40.1<br>(397 / 48.5) | 342 / 41.7<br>(407 / 50.1) |
| | All (log-uniform) | 543 / 67.9<br>(649 / 81.0) | 701 / 87.6<br>(814 / 102) | 702 / 87.5<br>(815 / 102) | 715 / 89.8<br>(827 / 103) |
| `mathri_pown_p0` | (0, π/2] × {-4, …, 4} | 39.1 / 14.1<br>(66.5 / 22.0) | 144 / 143<br>(173 / 174) | 143 / 144<br>(172 / 174) | 143 / 144<br>(173 / 174) |
| | All (log-uniform) | 70.1 / 65.7<br>(77.5 / 72.7) | 177 / 172<br>(197 / 193) | 176 / 172<br>(197 / 193) | 176 / 172<br>(197 / 193) |
| `mathri_pown_p0_x2` | (0, π/2] × {-4, …, 4} | 85.5 / 16.6<br>(99.9 / 23.0) | 174 / 87.9<br>(186 / 95.5) | 174 / 88.2<br>(186 / 95.5) | 174 / 87.9<br>(187 / 95.6) |
| | All (log-uniform) | 160 / 76.3<br>(178 / 84.5) | 257 / 129<br>(283 / 142) | 256 / 129<br>(282 / 142) | 257 / 129<br>(282 / 142) |
| `mathri_pown_p0_x4` | (0, π/2] × {-4, …, 4} | 112 / 15.9<br>(135 / 21.6) | 206 / 50.2<br>(230 / 55.6) | 209 / 50.1<br>(230 / 55.7) | 208 / 50.2<br>(231 / 55.8) |
| | All (log-uniform) | 291 / 69.1<br>(322 / 77.9) | 398 / 97.7<br>(444 / 108) | 398 / 97.5<br>(445 / 108) | 398 / 97.6<br>(444 / 109) |
| `mathri_pown_p0_x8` | (0, π/2] × {-4, …, 4} | 147 / 15.7<br>(196 / 20.8) | 265 / 32.2<br>(315 / 38.1) | 265 / 32.2<br>(315 / 38.2) | 264 / 32.2<br>(315 / 38.2) |
| | All (log-uniform) | 544 / 68.3<br>(620 / 77.3) | 674 / 84.3<br>(748 / 92.9) | 673 / 84.1<br>(748 / 92.8) | 673 / 84.1<br>(750 / 92.9) |
| `mathri_pown_p12` | (0, π/2] × {-4, …, 4} | 34.9 / 11.9<br>(45.6 / 13.4) | 141 / 140<br>(152 / 152) | 141 / 140<br>(152 / 152) | 141 / 140<br>(152 / 152) |
| | All (log-uniform) | 71.8 / 67.0<br>(79.7 / 74.5) | 174 / 173<br>(190 / 188) | 174 / 172<br>(191 / 189) | 174 / 173<br>(191 / 189) |
| `mathri_pown_p12_x2` | (0, π/2] × {-4, …, 4} | 81.6 / 12.2<br>(94.0 / 15.0) | 166 / 84.6<br>(183 / 92.1) | 168 / 84.6<br>(183 / 92.1) | 167 / 84.6<br>(183 / 91.9) |
| | All (log-uniform) | 153 / 73.4<br>(170 / 80.7) | 250 / 125<br>(274 / 138) | 250 / 125<br>(275 / 138) | 250 / 125<br>(275 / 138) |
| `mathri_pown_p12_x4` | (0, π/2] × {-4, …, 4} | 106 / 12.9<br>(121 / 15.2) | 201 / 48.8<br>(214 / 52.4) | 201 / 48.8<br>(215 / 52.4) | 201 / 48.8<br>(214 / 52.5) |
| | All (log-uniform) | 281 / 67.0<br>(309 / 74.0) | 388 / 96.0<br>(424 / 104) | 387 / 95.6<br>(424 / 104) | 388 / 96.0<br>(425 / 104) |
| `mathri_pown_p12_x8` | (0, π/2] × {-4, …, 4} | 115 / 11.2<br>(133 / 12.9) | 226 / 27.5<br>(245 / 29.6) | 226 / 27.5<br>(246 / 29.6) | 227 / 27.5<br>(245 / 29.5) |
| | All (log-uniform) | 508 / 63.8<br>(567 / 70.9) | 631 / 78.8<br>(692 / 85.7) | 631 / 78.9<br>(691 / 85.7) | 633 / 78.9<br>(692 / 85.7) |
| `mathri_pown_p25` | (0, π/2] × {-4, …, 4} | 32.0 / 10.5<br>(39.9 / 11.8) | 136 / 136<br>(147 / 147) | 136 / 136<br>(147 / 147) | 136 / 136<br>(147 / 147) |
| | All (log-uniform) | 70.5 / 65.9<br>(77.7 / 72.9) | 173 / 170<br>(189 / 186) | 173 / 171<br>(189 / 186) | 173 / 171<br>(187 / 186) |
| `mathri_pown_p25_x2` | (0, π/2] × {-4, …, 4} | 79.3 / 11.3<br>(88.9 / 13.2) | 165 / 83.8<br>(177 / 89.7) | 165 / 83.2<br>(178 / 89.7) | 166 / 83.7<br>(177 / 89.6) |
| | All (log-uniform) | 152 / 72.8<br>(169 / 80.4) | 249 / 125<br>(275 / 138) | 249 / 125<br>(275 / 138) | 250 / 125<br>(275 / 138) |
| `mathri_pown_p25_x4` | (0, π/2] × {-4, …, 4} | 106 / 11.6<br>(114 / 13.8) | 199 / 48.9<br>(212 / 51.9) | 200 / 49.2<br>(212 / 52.0) | 199 / 49.0<br>(212 / 51.9) |
| | All (log-uniform) | 275 / 65.6<br>(304 / 72.6) | 383 / 94.7<br>(421 / 104) | 384 / 94.7<br>(421 / 103) | 385 / 94.9<br>(421 / 104) |
| `mathri_pown_p25_x8` | (0, π/2] × {-4, …, 4} | 122 / 10.8<br>(136 / 12.4) | 234 / 28.3<br>(248 / 29.9) | 235 / 28.3<br>(247 / 29.9) | 235 / 28.2<br>(248 / 29.9) |
| | All (log-uniform) | 504 / 63.3<br>(556 / 69.6) | 629 / 78.3<br>(683 / 84.8) | 628 / 78.3<br>(683 / 84.7) | 630 / 78.2<br>(683 / 84.7) |
| `mathri_pown_in` | (0, π/2] × {-4, …, 4} | 57.2 / 19.9<br>(81.4 / 28.5) | 148 / 148<br>(169 / 171) | 148 / 148<br>(170 / 171) | 148 / 148<br>(169 / 171) |
| | All (log-uniform) | 70.8 / 65.7<br>(81.8 / 76.1) | 175 / 173<br>(196 / 196) | 175 / 173<br>(197 / 196) | 175 / 173<br>(197 / 196) |
| `mathri_pown_in_x2` | (0, π/2] × {-4, …, 4} | 90.4 / 26.2<br>(107 / 34.4) | 204 / 103<br>(222 / 112) | 204 / 103<br>(222 / 112) | 204 / 103<br>(221 / 112) |
| | All (log-uniform) | 167 / 78.5<br>(192 / 90.8) | 267 / 135<br>(299 / 150) | 266 / 135<br>(300 / 151) | 266 / 135<br>(300 / 151) |
| `mathri_pown_in_x4` | (0, π/2] × {-4, …, 4} | 126 / 24.6<br>(156 / 33.0) | 237 / 59.0<br>(268 / 66.8) | 237 / 59.0<br>(267 / 66.9) | 237 / 59.1<br>(268 / 66.9) |
| | All (log-uniform) | 299 / 71.5<br>(345 / 83.8) | 393 / 98.1<br>(453 / 113) | 394 / 98.3<br>(453 / 113) | 393 / 98.0<br>(454 / 113) |
| `mathri_pown_in_x8` | (0, π/2] × {-4, …, 4} | 190 / 22.5<br>(251 / 29.6) | 302 / 37.5<br>(365 / 45.4) | 302 / 37.5<br>(364 / 45.4) | 301 / 37.5<br>(364 / 45.4) |
| | All (log-uniform) | 569 / 71.5<br>(667 / 84.1) | 674 / 84.4<br>(781 / 98.1) | 676 / 84.7<br>(780 / 98.2) | 674 / 84.5<br>(783 / 98.2) |
| `mathri_powr_cr` | (0, π/2] × [-4, 4] | 63.9 / 15.2<br>(101 / 30.9) | 179 / 179<br>(212 / 215) | 181 / 181<br>(214 / 217) | 179 / 179<br>(210 / 215) |
| | All (log-uniform) | 37.8 / 37.9<br>(36.2 / 35.9) | 162 / 163<br>(165 / 165) | 164 / 164<br>(166 / 166) | 162 / 163<br>(164 / 164) |
| `mathri_powr_cr_x2` | (0, π/2] × [-4, 4] | 87.7 / 19.2<br>(110 / 28.6) | 199 / 102<br>(216 / 110) | 200 / 102<br>(217 / 109) | 200 / 102<br>(217 / 111) |
| | All (log-uniform) | 83.5 / 40.9<br>(80.8 / 39.0) | 182 / 90.6<br>(184 / 92.2) | 182 / 90.8<br>(185 / 92.6) | 183 / 91.0<br>(186 / 92.6) |
| `mathri_powr_cr_x4` | (0, π/2] × [-4, 4] | 116 / 18.4<br>(151 / 27.9) | 250 / 59.5<br>(285 / 69.2) | 250 / 59.7<br>(286 / 69.3) | 259 / 61.6<br>(296 / 71.0) |
| | All (log-uniform) | 174 / 42.2<br>(169 / 41.2) | 281 / 67.0<br>(288 / 69.4) | 282 / 67.7<br>(289 / 69.6) | 291 / 69.2<br>(300 / 71.3) |
| `mathri_powr_cr_x8` | (0, π/2] × [-4, 4] | 148 / 17.4<br>(222 / 25.9) | 310 / 38.1<br>(376 / 46.5) | 311 / 38.3<br>(379 / 46.1) | 326 / 39.9<br>(390 / 47.9) |
| | All (log-uniform) | 369 / 45.7<br>(358 / 44.5) | 454 / 56.7<br>(473 / 59.1) | 455 / 56.6<br>(474 / 59.2) | 467 / 57.9<br>(485 / 60.2) |
| `mathri_powr_p0` | (0, π/2] × [-4, 4] | 63.6 / 12.6<br>(93.9 / 23.2) | 145 / 145<br>(177 / 181) | 146 / 146<br>(175 / 180) | 145 / 146<br>(177 / 179) |
| | All (log-uniform) | 34.8 / 35.2<br>(34.8 / 35.4) | 118 / 117<br>(120 / 119) | 118 / 117<br>(119 / 118) | 118 / 117<br>(118 / 117) |
| `mathri_powr_p0_x2` | (0, π/2] × [-4, 4] | 83.8 / 15.5<br>(98.7 / 22.5) | 168 / 85.0<br>(184 / 92.7) | 169 / 85.2<br>(183 / 92.6) | 168 / 85.2<br>(182 / 92.7) |
| | All (log-uniform) | 80.2 / 37.8<br>(80.9 / 38.1) | 167 / 84.5<br>(174 / 85.3) | 167 / 84.6<br>(171 / 85.2) | 169 / 84.6<br>(171 / 85.4) |
| `mathri_powr_p0_x4` | (0, π/2] × [-4, 4] | 111 / 15.7<br>(132 / 21.2) | 206 / 49.4<br>(226 / 55.8) | 206 / 49.6<br>(228 / 55.6) | 206 / 49.6<br>(227 / 55.6) |
| | All (log-uniform) | 169 / 40.5<br>(172 / 41.2) | 270 / 64.1<br>(271 / 64.8) | 270 / 64.3<br>(271 / 64.5) | 270 / 64.2<br>(271 / 64.4) |
| `mathri_powr_p0_x8` | (0, π/2] × [-4, 4] | 140 / 15.2<br>(188 / 19.9) | 263 / 32.0<br>(308 / 38.3) | 263 / 32.3<br>(307 / 38.1) | 263 / 32.1<br>(306 / 37.9) |
| | All (log-uniform) | 340 / 42.3<br>(347 / 43.0) | 455 / 56.4<br>(462 / 57.4) | 456 / 56.4<br>(461 / 57.4) | 455 / 56.4<br>(462 / 57.3) |
| `mathri_powr_p12` | (0, π/2] × [-4, 4] | 63.1 / 10.0<br>(77.0 / 11.9) | 144 / 144<br>(162 / 164) | 145 / 144<br>(163 / 164) | 144 / 146<br>(162 / 163) |
| | All (log-uniform) | 34.9 / 35.2<br>(35.0 / 35.5) | 118 / 117<br>(119 / 119) | 118 / 117<br>(119 / 118) | 118 / 117<br>(118 / 117) |
| `mathri_powr_p12_x2` | (0, π/2] × [-4, 4] | 80.6 / 11.5<br>(92.5 / 14.3) | 167 / 84.7<br>(180 / 89.7) | 168 / 84.7<br>(178 / 89.5) | 168 / 84.7<br>(178 / 89.0) |
| | All (log-uniform) | 79.3 / 37.4<br>(80.2 / 37.1) | 167 / 84.0<br>(170 / 84.8) | 167 / 84.3<br>(170 / 84.6) | 168 / 84.3<br>(168 / 85.0) |
| `mathri_powr_p12_x4` | (0, π/2] × [-4, 4] | 104 / 12.0<br>(119 / 14.7) | 196 / 47.5<br>(216 / 52.4) | 197 / 47.7<br>(215 / 52.0) | 197 / 47.6<br>(215 / 51.7) |
| | All (log-uniform) | 164 / 38.9<br>(165 / 39.1) | 263 / 62.5<br>(264 / 62.9) | 263 / 62.5<br>(264 / 62.6) | 263 / 62.7<br>(264 / 62.4) |
| `mathri_powr_p12_x8` | (0, π/2] × [-4, 4] | 111 / 10.9<br>(131 / 12.8) | 223 / 26.9<br>(241 / 29.6) | 223 / 27.0<br>(241 / 29.3) | 223 / 26.9<br>(241 / 29.3) |
| | All (log-uniform) | 326 / 40.4<br>(324 / 40.0) | 436 / 53.6<br>(437 / 54.0) | 437 / 53.9<br>(437 / 53.9) | 437 / 53.8<br>(437 / 53.8) |
| `mathri_powr_p25` | (0, π/2] × [-4, 4] | 59.8 / 8.6<br>(70.8 / 10.1) | 144 / 143<br>(154 / 156) | 144 / 144<br>(154 / 156) | 144 / 144<br>(154 / 156) |
| | All (log-uniform) | 34.9 / 35.3<br>(35.1 / 35.6) | 117 / 117<br>(119 / 119) | 117 / 117<br>(118 / 118) | 118 / 117<br>(118 / 117) |
| `mathri_powr_p25_x2` | (0, π/2] × [-4, 4] | 77.4 / 10.8<br>(87.1 / 12.5) | 163 / 81.8<br>(174 / 87.2) | 164 / 82.2<br>(173 / 87.1) | 164 / 82.4<br>(172 / 86.7) |
| | All (log-uniform) | 79.2 / 37.3<br>(79.3 / 36.9) | 167 / 84.1<br>(171 / 84.5) | 167 / 84.0<br>(168 / 84.5) | 168 / 84.3<br>(168 / 84.4) |
| `mathri_powr_p25_x4` | (0, π/2] × [-4, 4] | 101 / 10.9<br>(113 / 13.0) | 199 / 47.8<br>(211 / 51.2) | 199 / 48.3<br>(212 / 50.4) | 199 / 47.7<br>(207 / 50.6) |
| | All (log-uniform) | 163 / 39.0<br>(163 / 38.7) | 262 / 62.2<br>(263 / 62.5) | 262 / 62.4<br>(263 / 62.4) | 262 / 62.3<br>(263 / 62.2) |
| `mathri_powr_p25_x8` | (0, π/2] × [-4, 4] | 112 / 9.9<br>(122 / 11.7) | 224 / 26.7<br>(233 / 28.4) | 223 / 26.8<br>(232 / 28.3) | 223 / 26.8<br>(232 / 28.2) |
| | All (log-uniform) | 324 / 39.9<br>(324 / 40.3) | 438 / 53.5<br>(442 / 54.5) | 437 / 53.8<br>(442 / 54.3) | 437 / 53.8<br>(441 / 54.1) |
| `mathri_powr_in` | (0, π/2] × [-4, 4] | 70.7 / 18.8<br>(102 / 33.0) | 156 / 161<br>(190 / 193) | 156 / 161<br>(190 / 192) | 156 / 161<br>(190 / 192) |
| | All (log-uniform) | 31.6 / 32.5<br>(32.4 / 32.8) | 127 / 128<br>(129 / 129) | 127 / 128<br>(129 / 129) | 127 / 128<br>(128 / 129) |
| `mathri_powr_in_x2` | (0, π/2] × [-4, 4] | 93.4 / 22.2<br>(113 / 30.7) | 195 / 101<br>(213 / 108) | 196 / 101<br>(213 / 108) | 195 / 101<br>(212 / 108) |
| | All (log-uniform) | 86.6 / 38.5<br>(89.0 / 39.5) | 179 / 89.8<br>(182 / 91.1) | 179 / 90.1<br>(182 / 90.9) | 179 / 90.0<br>(181 / 90.6) |
| `mathri_powr_in_x4` | (0, π/2] × [-4, 4] | 122 / 20.7<br>(155 / 30.2) | 226 / 57.1<br>(256 / 65.4) | 226 / 57.2<br>(255 / 65.0) | 226 / 57.0<br>(256 / 65.0) |
| | All (log-uniform) | 165 / 38.8<br>(171 / 40.0) | 255 / 63.2<br>(263 / 65.2) | 256 / 63.1<br>(263 / 64.8) | 255 / 63.3<br>(262 / 64.9) |
| `mathri_powr_in_x8` | (0, π/2] × [-4, 4] | 170 / 20.3<br>(234 / 27.4) | 291 / 35.9<br>(354 / 43.5) | 293 / 36.0<br>(352 / 43.4) | 292 / 35.8<br>(353 / 43.3) |
| | All (log-uniform) | 329 / 41.0<br>(338 / 42.1) | 428 / 53.0<br>(450 / 55.2) | 427 / 53.2<br>(453 / 55.5) | 429 / 53.1<br>(448 / 54.9) |

A cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the tables above**: `tests/bench_table.c`'s inputs and loops, clang 23 `-O3 -march=x86-64-v3`, round-to-nearest, latency / throughput in ns, the minimum of two runs.

| Function | before | now | |
|---|---|---|---|
| `mathri_pow_cr` | 44.0 / 26.0 | 25.3 / 10.7 | CORE-MATH 44.2 / 29.1, glibc 34.8 / 13.7 |
| `mathri_pow_cr_x4` | 98.4 / 20.7 | 40.0 / 8.0 | |
| `mathri_powr_cr` | 44.3 / 26.2 | 25.4 / 10.7 | |
| `mathri_pown_cr` (`\|n\| ≤ 20`) | 52.7 / 36.5 | 24.9 / 12.3 | |
| `mathri_pow_p0` | 29.2 / 12.2 | unchanged | |

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the table above**, what each public name ran before the programs of [Programs with FMA](#programs-with-fma) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of three runs. The clock drifted by up to 25% between runs, so compare within a row.

| Function | before | now | `_x4` before | `_x4` now |
|---|---|---|---|---|
| `mathri_pow_p25` | 18.3 / 7.57 | 13.9 / 4.05 | 35.3 / 5.88 | 24.7 / 3.37 |
| `mathri_pow_p12` | 18.3 / 7.57 | 16.6 / 4.80 | 35.3 / 5.88 | 25.6 / 3.66 |
| `mathri_pow_p0` | 18.3 / 7.57 | 18.4 / 6.13 | 35.3 / 5.88 | 30.6 / 5.45 |
| `mathri_pow_in` | 32.2 / 15.1 | 20.6 / 9.99 | 48.0 / 8.98 | 35.0 / 6.84 |
| `mathri_pow_cr` | 18.3 / 7.57 | unchanged | 31.5 / 6.21 | unchanged |
| `mathri_powr_p25` | 20.2 / 6.03 | 14.3 / 3.86 | 35.4 / 5.94 | 24.7 / 3.38 |
| `mathri_powr_p12` | 20.2 / 6.03 | 16.5 / 4.56 | 35.4 / 5.94 | 25.6 / 3.58 |
| `mathri_powr_p0` | 18.3 / 7.61 | 18.0 / 5.89 | 35.4 / 5.94 | 30.7 / 5.47 |
| `mathri_powr_in` | 32.3 / 14.4 | 19.6 / 9.63 | 50.9 / 9.50 | 37.0 / 7.17 |
| `mathri_powr_cr` | 18.3 / 7.61 | unchanged | 33.3 / 6.62 | unchanged |
| `mathri_pown_p25` | 16.7 / 6.58 | 10.8 / 4.40 | 39.4 / 6.86 | 27.3 / 4.06 |
| `mathri_pown_p12` | 16.7 / 6.58 | 12.9 / 5.67 | 39.4 / 6.86 | 28.2 / 4.28 |
| `mathri_pown_p0` | 15.0 / 6.97 | 14.6 / 6.12 | 39.3 / 7.76 | 32.7 / 6.13 |
| `mathri_pown_in` | 24.2 / 13.3 | 15.7 / 8.72 | 57.7 / 13.5 | 39.7 / 8.84 |
| `mathri_pown_cr` | 15.0 / 6.97 | unchanged | 39.5 / 8.52 | 32.6 / 6.80 |

## What is proved

`Mathri/Pow/Spec.lean`, as for binary32 ([`powf.md`](powf.md)). The real value is `powR x y`: `|x|^y`, negated for `x < 0` and `y` an odd integer. On its domain, `mathri_pow_cr` and `mathri_powr_cr` return `RN(powR x y)`, or `±∞` from the overflow threshold up (`RN64`, `PowSpec64CR` and `PowrSpec64CR`), and `mathri_pow_p0` and `mathri_powr_p0` are within an ulp of `powR x y` (`Close64` at `p = 0`, `PowSpec64` and `PowrSpec64`), or return `±∞` where a value within an ulp lies beyond the largest finite binary64. The domain is:

* `pow`: finite `x ≠ 0` and `y`, with `x > 0` or `y` an integer (`PowDom64`);
* `powr`: finite `x > 0` and `y` (`PowrDom64`).

Every other input gets the value Annex F gives (`PowEnds64`, `PowrEnds64`). Only `_cr` promises Annex F's flags as well (see the [README](../README.md)); `tests/flags_sample.c` checks them.

## Programs with FMA

Every tier is a fast path in front of a whole certified program, which it calls cold (`front1` and `front2` in `Mathri/Pow/F64/Front.lean`): on a positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (`pown`: `|n| ≤ 2^53`) a short kernel runs, and where it cannot answer, or on any other input, the program behind it does. The kernels answer a result beyond the range of binary64 themselves: `+∞` for an exponent above 1033 and `+0` below -1085 (1025 and -1077 for `_p12` and `_p25`), with the enclosures `[2^1024 - 2^971, +∞]` and `[+0, 2^-1074]` for `_in` (`Mathri/Pow/F64/Far.lean`). The cold path costs an SPMD program a call per lane, so what is left to it matters there: a wide input distribution that sends one lane in ten to it makes most x8 calls take it. Hence the arms beside the kernels, which cost the common path nothing:

- `_pN` answer results next to and below `2^-1022` too: the kernel's exponential with `T·2^128`, scaled down by one more product, whose rounding fits in the promise (`Mathri/Pow/F64/Down.lean`);
- `n = 0` of `pown` gives `1` beside the kernel (`front1x` in `Front.lean`): a branch in scalar code, a select in SPMD code, where one such lane would send the whole vector to the cold path. For `_cr` only the SPMD versions do so (`pown_cr_spmd` in `CR/LnInst.lean`): the scalar program lost 14% of its throughput to it;
- for `0 < |y| < 2^-70`, below the guard, `_pN` of `pow` and `powr` return `1`, and `_in` `1` with its neighbour on the side of `y·log2 x` (`front1q`, `front2q`, `Mathri/Pow/F64/TinyY.lean`).

Left to the cold path are the exponents between the kernel's range (`|t| < 1012` for `_cr`'s, 1020 for `_pN`, 896 for `_in`) and the bounds above, subnormal `x`, the results `_in` cannot decide, and for `_cr`, `_in` and `_p0` an `x` so close to `1` that `y·log2 x` leaves the low part of the logarithm too large (`|tl| ≥ 2^-6`). That program is described below ([The program behind them](#the-program-behind-them)), or is `_cr`'s or `_in`'s. The special values carry over from it, since the kernel meets none (`Mathri/Pow/Patch.lean`).

The kernels share their reduction and tables (`CR/DdData.lean`: 256 rows `R`, `Lh`, `Ll`, `RN(Lh + Ll)`; `Exp2/F64/P0/Data.lean`: `2^(j/256)`):

    x = 2^k·z,  r = z·R - 1       exact, |r| ≤ 29/10000
    log2 x = k + Lh + Ll + log2(1 + r)

| | logarithm | result |
|---|---|---|
| `_cr` | a double-double sum | the fast path of [Correct rounding](#correct-rounding), unchanged |
| `_in` | the same | the two neighbours of the kernel's value |
| `_p0` | the same | the kernel's value, no rounding test |
| `_p12` | one binary64, degree 6 | exponential of degree 3 |
| `_p25` | one binary64, degree 4 | exponential of degree 2 |

**`_in` and `_p0`** (`CR/Fast{Ker,Red,Ends,Fns}.lean`, instances in `IN/FsInst.lean` and `P0/FsInst.lean`) take the kernel of `_cr`'s fast path, `T·(1 + q) ≈ 2^X` with a known error. `_p0` returns its sum. `_in` returns `RN(v - w)` and `RN(v + w)` for a `w` just below half an ulp of `v`, less the error of this very run (a width that grows with the exponent's low part, `Mathri/F64/NbrW.lean`; for a power of two `T` and a result below it, half an ulp is that of the lower binade): when their words differ by one, `x^y` lies strictly between them, with no integer step and no axiom. `pown_in` answers `n = 0` and `n = 1`, whose results are binary64 numbers, first.

**`_p12` and `_p25`** (`LiteKer.lean`, `LiteRed.lean`, `LiteTier.lean`, `LitePoly.lean`; instances in `P12/LiteInst.lean` and `P25/Inst.lean`) compute in plain binary64, in one pass with one test:

    s = k + RN(Lh + Ll),  g = fma(r², Q(r), fma(r, C1, s)),  t = y·g
    |t| < 1020                    else ±∞, 0, a subnormal result or the program behind
    n = RN(256·t),  2^t = fma(T, u·P(u), T),  T = 2^(n/256),  u = t - n/256

`g` is within `4.7·2^-53` of `log2 x` relatively for `p12` and `2^-37.8` for `p25` (`ltL_spec`), and the result within `2^12` and `2^25` ulp (`tier12_ok`, `tier25_ok`): the error is that of `t`, so it grows with `|t|`. `RN(Lh + Ll)` and the sum with `k` lose at most `2^-53·(1.01·|log2 x| + 0.53)`, of which the constant is multiplied by `y`: `_p12` therefore takes `|t| < 1020` for `|y| < 1536` and `|t| < 768` beyond (`Lim` in `LiteKer.lean`). `rootn_p12`, whose exponents stay below 540 but for `n = ±1`, keeps 768. The range is tested before the exponential, whose scaled table word could otherwise be that of a signaling NaN and raise a flag. No axiom.

## The program behind them

`Mathri/Pow/F64/Fn.lean`. The core, `pdMag`, takes the word `ax` of `|x|` (finite, nonzero) and `y`:

    (h, l) = log2 a               the kernel of log2_cr (Mathri.Log2.l64Ker), 37·2^-69 relatively;
                                  subnormal a scaled by 2^52 first
    hn = h + l, ln = (h - hn) + l exact renormalization (pd_renorm)
    th = y·hn
    tl = fma(y, hn, -th) + y·ln   th + tl ≈ y·log2 a (pd_t)
    th ≥ 1024 + 2^-41             → +∞, raising overflow
    th ≤ -1075                    → +0, raising underflow
    (th', fl, sb) = the kernel of exp2 on th (Mathri.Exp2.e64Ker)
    fl' = fma(th' + fl, tl·C1, fl)        first order in tl (pdFl, C1 ≈ ln 2)
    Y = RN(th' + fl') ∈ [1/2, 2); W = word(Y) + ie·2^52 (from sb), the word of Y·2^ie
    th < -1020   → (W + 64·2^52)·2^-64    (raising underflow if subnormal)
    th < 1022    → W
    otherwise    → (W - 2^52)·2           (may overflow)

The errors (`Err.lean`, `Core.lean`: `pd_comp`) add up to less than `7·2^-57` relatively, below half an ulp, so `Y` is within an ulp of `2^(y·log2 a - ie)` and the result within an ulp of `a^y` (`pdMag_spec`, for `|y| ≤ 2^64`). The main path of `exp2` (`Mathri.Exp2.F64`, `p0_normal`, `p0_sub`) takes that error as a parameter. From `|y| = 2^64` on, `a^y` is `1` (`a = 1`) or beyond `2^±2048` (`pd_big` in `Big.lean`: a binary64 `a ≠ 1` has `|log2 a| > 2^-53`), and the core's word (`pdMagW`) returns `1`, `+∞` or `+0` directly. That word is masked with `0x7fff…`: one AND in the C, where a proof that the core's result has no sign bit would need one per branch.

The shells (`Shell.lean`, `ShellR.lean`, `Word.lean`) are those of `powf` and `powrf` on binary64 words: special values, the sign, and whether `y` is an integer and odd, from its word. `pow_p0` and `powr_p0` (`P0/Spec.lean`) prove the promise with no axiom, and `P0/Inst.lean` certifies `mathri_pow_p0` and `mathri_powr_p0` with the tables and coefficients of the binary64 `log2` (whose polynomial tail uses Estrin's scheme) and `exp2`. In `P0/Inst.lean`, `CR/Inst.lean` and `IN/Inst.lean`, positive-normal wrappers (`P0/FastWrap.lean`, `CR/FastWrap.lean` and `IN/FastWrap.lean` under `Mathri/Pow/F64/`, sharing `Mathri/Pow/F64/FastWrap.lean`) test for finite positive normal `x` and finite `y` (or `|n| ≤ 2^53` for `pown`) up front so the common path skips the special-case shell, calling the full shell only as a cold fallback (`*_slow`).

With FMA, `P0/Inst.lean`'s `pow_p0` and `powr_p0` take a shorter fast path first (`P0/Ln*.lean`, `pfMagW`, `pfFastIR`), on positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (`pq64FastW`):

    H + L ≈ log x         the kernel of log2 (its table, l64KerB) around a body in
                          natural logarithms (pfBody: Ah + Al = s0·ln 2 + Ll·LN2H,
                          wh - wh²/2 + wh³·P(wh) on Fast2Sums; pfBody_ok)
    th + tl ≈ y·log2 x    (y·(IL2H + IL2L))·(H + L) as a double-double (pfT, pfT_spec:
                          within 1128·2^-65, |tl| ≤ 2^-36)
    |th| < 1012           else the core above (pow_core)
    2^(th + tl)           exp2_p0's reduction and table T256 (p1_red, p0T_spec), with tl
                          folded into the polynomial: q = r·Q(r) + (tl·(E1 + 2E2·r) + tr),
                          result t + t·q (pfE_spec, faithful)

The log2 kernel's body contract (`L64BodyOKS` in `Mathri/Log2/F64/Spec.lean`) carries the factors `a`, `b`, `m` of its error terms so that the low part `L` is bounded by `2^-47·|log x|`, which keeps `|tl| ≤ 2^-36` and the cross term `tl·r` of `2^(r + tl)` within the budget. The body needs `2·|z·R - 1| + 2^-40 ≤ |Lh|` on every entry but the one around `1` (`l64OrdOK`, checked on the table in `P0/LnOrd.lean`), so that `Lh·ln 2 + wh` is a Fast2Sum. The errors add up to about `40·2^-60` relatively (`pfE_spec`), below `2^-54`. The other inputs, and `|th| ≥ 1012`, run the shell in a cold call (`pow_p0_slow`, `powr_p0_slow`) around the core `pow_ln_core`, which takes the same fast path on `|x|` and falls back to the core above (`pow_core`). With FMA, the `pown_p0` of `P0/LnInstN.lean` takes the same fast path on `y = n` as a binary64 (exact for `0 < |n| ≤ 2^53`, `pq64FastNCRW`) and runs `pown_p0`'s core otherwise (`P0/LnWrapN.lean`, `pfnMagW`); the FMA-free programs keep `pow_core` alone.

## Correct rounding

`mathri_pow_cr` (`Mathri/Pow/F64/CR/`, axiom `Mathri.TMD.pow_tmd`) runs the shell of `pow_p0` around another core (`Fn.lean`):

    |y| ≥ 2^64                → as p0 (+∞, +0 or 1, exactly)
    |y| < 2^-70               → 1
    th, tl as p0's
    th ≥ 1025                 → +∞
    th ≤ -1076                → +0
    -1021 < th < 1023         → the fast path: its word when Ziv's test passes
    otherwise                 → pow_accurate(W, wy, ax, y): the mid path, then the integer path

The fast path (`Fast.lean`, `Ziv.lean`) is `p0`'s core up to `th' + fl'`, rounded twice, as `RN(th' + RN(fl' ∓ RN(th'·E)))`, with a width `E = RN(|th|·2^-63 + 2^-62)` that grows with `|th|`, since the exponent's error is relative to it. When the two agree, they are `RN(2^(y·log2 a - ie))` (`pc_ziv`), and the word plus `ie·2^52` is `RN(a^y)` (`pcFast_spec`).

With FMA, `mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` run two stages before that program (`CR/LnInst.lean`), each a `Mathri.Pow.F64.Stage` (`CR/Stage.lean`): a program that returns a value and a flag, `0` where the value is proved to be `RN(x^y)`. Both run on a positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (`0 < |n| ≤ 2^53`), rest on no axiom, and never meet a special value, so those carry over from the program behind them (`Stage.ends`, `endsR`, `endsN`).

**The fast path** (`Mathri.Pow.F64.Fs`, `CR/Fast{Fn,Poly,Log,Mul,Exp,Stage}.lean`):

    x = 2^k·z, r = z·R[j] - 1       exact, |r| ≤ 3/1024: 256 cells, a table of R, Lh, Ll
    sh = RN(k + Lh + C1·r)          lo = r²·Q(r) + (what sh lacks) + Ll,  Q of degree 5
    th = RN(y·sh)                   tl = y·lo + (what th lacks)
    n/256 ≈ y·(sh + c2·r²)          rr = th - n/256,  re = rr + tl
    q ≈ (1 + Tt)·2^re - 1           T·(1 + Tt) ≈ 2^(n/256), the table of exp2_p0
    e = |tl|·2^-50 + 2^-61          the test: RN(T + T·(q - e)) = RN(T + T·(q + e))

It returns `RN(T + T·q)`, computed beside the test rather than from it, so the test adds no latency. Its accuracy comes from two choices. The index `n` is taken from an approximation of `y·log2 x` that has the quadratic term, so `re` stays within `1/501` although `tl` may reach `2^-6` (`fsMul_spec`). And the errors of `lo` are relative to `r²`, so to `tl` (`fsLog_spec`: `2.75·2^-53·r² + 2^-80·|sh|`), which the first term of `e` covers. `q` is within `7.2·2^-53·|tl| + 1.48·2^-62` of the bracket of `x^y` (`fsq_spec`). `q ∓ e` round too, by up to `2^-63`, which is why the constant of `e` is `2·2^-62` (`fsRun_spec`). `|th| < 1012` and `|tl| < 2^-6` are tested before the exponential (`fsRange`): elsewhere the word of `T` could be that of an infinity or a NaN, and its operations would raise flags.

**The double-double stage** (`Mathri.Pow.F64.Dd`, `CR/Dd*.lean`), a cold call (`pow_cr_slow`, `powr_cr_slow`, `pown_cr_slow`), takes the 0.57% of the inputs of `tests/bench_table.c` that the fast path leaves. It computes `log2 x`, the product and `2^X` in double-double on the same tables, and tests with the relative width `min(|y|·2^-75, |X|·2^-67) + 2^-70` (`ddRun_spec`). `Mathri.IR.SL` bounds its rounding errors by computation; `tools/gen_pow64_dd.py` writes the table (`CR/DdData.lean`). About 0.001% of those inputs pass on to the program above (`pow_cr_acc`, `powr_cr_acc`, `pown_cr_acc`), which can fail as before.

The program behind them has a double-double [mid path](#the-mid-path) of its own, for `2^-60 ≤ |y| < 2^13`. It cannot replace this stage as it is: the inputs that the fast path leaves with `|y| ≥ 2^13` (`x` near `1`) would all go to the integer path. Without this stage, on the cloud x86 machine of [Timings](#timings) (`-march=x86-64-v4`, 65,536 pairs, throughput in ns): typical inputs 10.3 → 10.5, `pow` on random `x` with `|y·log2 x| ≤ 1000` 10.3 → 10.7, `pown` on `1/4 < x < 4` with `|n·log2 x| ≤ 1000` 11.5 → 30.7, `x` within `2^-12` of `1` with the same exponents 45 → 151.

The work versions `pow_cr_ln`, `powr_cr_ln` and `pown_cr_ln` are the programs without these two stages: `pow_p0`'s natural-logarithm fast path (`CR/Ln*.lean`), rounded at the two ends of the width `fma(|th|, 1.125·2^-65, 1.625·2^-62)` (`pzE_spec`), and the program above.

### The mid path

`pow_accurate` is cold. It runs `pow_accurate_word`, which first tries the double-double mid path `pow_mid` (`Mathri/Pow/F64/CR/AccMid.lean`, `AccMidSpec.lean`) and calls the integer path `pow_accurate_int` only where that does not decide. The mid path takes the integer path's words (`x`, scaled by `2^52` if subnormal, `y`'s significand, sign and exponent), and runs for `2^-60 ≤ |y| < 2^13` and `x ≠ 1`:

    (Lh, Ll) = ddLog2(x)                  log2 x as a double-double, within |L|·2^-100 + 2^-94
    (Xh, Xl) = y·(Lh, Ll)                 by FMA, renormalized
    w = (|Xh|·2^-98 + 2^-94·|y|)·ln 2⁺ + 2^-93
    2^(Xh + Xl) rounded with width w      for -1021 < Xh < 1022 (ddRoundW; _in: ddRoundInW)

`ddExp2` is within `(127/128)·2^-93` relatively (`Mathri.Exp2.ddExp2_spec`), so where `ddRoundW` decides, its word is `RN(x^y)` (`paMid_spec`), and `ddRoundInW`'s is a cell that holds `x^y` (`paMidIn_spec`), with no axiom. It never decides an exact `x^y`: midpoints and, for `_in`, binary64 results go on to the integer path. Above `|y| = 2^13` the error of `y·L` would pass the `2^-80` that `ddRound_spec` allows; below `2^-60` the width would fall under what the proof of the last step needs. The kernels are shared with `rootn` and `compoundn`: `Mathri/Log2/F64/Dd` (`ddLog2`), `Mathri/Exp2/F64/Dd` (`ddExp2`, `ddRoundW`) and `Mathri/F64/Dd`, on the reductions and tables of the fast paths of `log2` and `exp2`, with the coefficients of `tools/gen_dd64.py`.

### The integer path

`pow_accurate_int` is the straight-line word program of `LinAcc.lean`, `LinLog.lean`, `LinT.lean`, `LinExp.lean` and `LinOut.lean`, modelled on naturals in `Acc.lean`:

1. `log2`: the reduction of the binary64 `log2` (`Mathri.Log2.l64AccRed`) on the word `W` of `x` (scaled by `2^52` if subnormal), then a Horner scheme of 34 terms in fixed point `2^320`, give `S1`, `S2` with `(S1 - S2)/2^320 ≈ log2 x` (`paLog_err`).
2. `T = ⌊Y·|S1 - S2|/2^(1139 - e)⌋ ≈ |y·log2 x|·2^256`, with `Y` the significand of `y` and `e` its exponent field; `Toff = 2048·2^256 ± T` is within 3 units of `(2048 + y·log2 x)·2^256` (`paToff_err`).
3. `exp2` in fixed point `2^256`: two tables of `2^(i/64)` and `2^(i/4096)` and a polynomial of degree 17 give `N = 2^256 + R` within 19 units below `2^f·2^256`, `f` the fraction of `Toff/2^256` (`paExp_spec`).
4. The output (`paOut`, `AccOut.lean`): `N` is rounded at bit `203 + a` (`a` the subnormal shift) from both ends of `N ± 64`. When the two agree, or the upper is even, that is `RN(x^y)` (`paOut_spec`); otherwise the word program returns `paUnd`.

`paAcc_spec` (`AccSpec.lean`) puts the steps together, for finite `x > 0` and `y` with `953 ≤ be(y) ≤ 1086` and `|y·log2 x| ≤ 1100`, the inputs that reach it. The data (`AccData.lean`) are checked by `decide` (`PAccOK`, `paLinOK`).

### The exact path

On `paUnd`, `pow_accurate` runs `pow_exact` (`Exact.lean`), which decides `x^y` when it is a midpoint of binary64, by integer arithmetic, and fails (`Mathri.IR.Exp.fail`) otherwise. With `x = mx·2^(ex-1075)` and `|y| = my·2^(ey-1075)` stripped of trailing zeros:

* `mx = 1`: `x^y = 2^((ex-1075)·y)` is a midpoint only at `2^-1075`, which rounds to `+0` (as `0.25^537.5`);
* otherwise `y = n/2^k` with `n ≤ 34`, `k ≤ 5`: `r`, the `2^k`-th root of `mx` (`k` integer square roots, each checked by squaring), and `m = r^n < 2^54`, give `x^y = m·2^(eb-1075)`, a midpoint when `m` is odd and `eb = 0` or `2^53 < m`.

Where it does not fail, its word is `RN(x^y)` with no axiom (`px_sound`, `ExactSound.lean`). It takes every midpoint (`px_mid`, `Mid.lean`): `x^y = M·2^f` with `M` odd gives, by unique factorization, `mx = r^(2^k)`, `M = r^N` and `d·N = f·2^k` for `y > 0`, and `mx = M = 1` for `y < 0` (`MidReal.lean`). Then `r ≥ 3` bounds `k` and `n`, and the checks pass (`MidWord.lean`).

### The axiom

Where `pow_accurate_word` returns `paUnd`, `x^y` lies within `2^-248·x^y` of a midpoint (`paAcc_und`, `Und.lean`). Where `x^y` is that midpoint, the exact path takes it; elsewhere the run fails. `powCR_exact` (`Spec.lean`): a run that does not fail returns `RN(x^y)`, with no axiom. So the program never returns a wrong result, and the only question an axiom can settle is where no run fails.

`pow_tmd` (`CR/TMD.lean`) settles it only where searches back it: for `y` an integer `n` with `-180 ≤ n ≤ -3` or `4 ≤ n ≤ 13113`, no midpoint lies within `2^-248·x^n` of `x^n` unless `x^n` is that midpoint. For a fixed `n`, `x ↦ 2x` multiplies `x^n` by `2^n`, so one binade of `x` holds every significand of `x^n` and the search is that of a function of one variable. Vincent Lefèvre ran it for `x^n` and `x^-n`, `3 ≤ n ≤ 180` ([hrcases-powint.xz](https://www.vinc17.net/research/testlibm/hrcases/)), and for `x^n`, `4 ≤ n ≤ 13113` (his `readres.out`, in CORE-MATH's `pow.wc`), near the binary64 numbers and the midpoints. Every `n` there has listed cases down to the same threshold, about `2^-100·x^n`, as a complete search gives; the hardest is `pow(0x1.c72ce7406b3cep-1, 1776)`, at `2^-117.95·x^n`, 130 bits from the axiom's bound. `tools/tmd_pow64.c` checks every listed case in the domain against the bound (337,694 inputs, 4,604 of them exact midpoints) and that every `n` is listed. For `-3 ≤ n ≤ 4` no search is needed: with `x = M·2^e`, the difference between `x^n` and a 54-bit number `Q·2^f` (or between `1` and `Q·2^f·x^-n` for `n < 0`) is an integer multiple of a power of two that leaves it 0 or larger than `2^-214·x^n` (`zpow_far54`, `Mathri/Pow/F64/ZpowFar.lean`).

So no run with `y` an integer from `-180` to `13113` fails (`powCR_noFail`, `NoFail.lean`; `PowNFy`, `PowNF64` in `Pow/Spec.lean`). No search covers any other `y`: about 2^125 pairs reach the accurate path, and a [study of the cost](https://github.com/lifthrasiir/mathri-tmd/tree/main/binary64-study) finds no method below about one step per pair (for `pown` alone, `2^11 ≤ |n| < 2^44` costs about 2^61 steps). A TMD axiom there would be a heuristic, not a search result, and would make the failing node dead code in the proofs: a program without it would be proved correct just as well. There the program keeps its failing node, which the heuristic says no input reaches (about 2^-69 expected failures over every pair), and the promise (`PowSpec64CR`, `CertifiedPowCR` in `Inst.lean`) says a run may fail (`Family.mayFail`). CORE-MATH's `pow` does the same: its last phase reports a failure. None of the 1,003,594 pairs of `pow.wc` fails.

`mathri_powr_cr` runs the shell of `powr_p0` around the same core, which the C shares (`pow_core_cr`, `pow_accurate`). The shell consults the core only on finite `x > 0`, `x ≠ 1`, and finite `y ≠ 0` (`powrGF`, `SpecR.lean`), so `powrCR_exact` and `powrCR_noFail` follow from the core's theorems, with the same axiom and the same `y`.

## `pown`

`n` is an `int64_t`, which a binary64 holds exactly only for `|n| ≤ 2^53`.

`mathri_pown_p0` (`FnN.lean`, `CoreN.lean`, `Split.lean`) splits `n = nh + nl` exactly: `nh = RN(n)`, `nl = n - nh` as an integer, then converted, `|nl| ≤ 2^10` (`pn_split`). The core takes `p0`'s `th0`, `tl0` on `nh`, then `c = nl·hn`, `th = th0 + c` and `tl = tl0 + ((th0 - th) + c)` (`pnTh`, `pnTl`), which keep `pow`'s bounds (`pn_crude`, `pn_t`), and goes on as `pow`'s core; the overflow test is `th ≥ 1024 + 2^-40` (`w1024q`), since `|tl|` can now reach `2^-41`. The shell (`ShellN.lean`, the format-free part in `Mathri/Pow/ShellN.lean`) gives `n = 0`, NaN, zeros and infinities their Annex F values, and the sign of odd `n` for `x < 0`.

`mathri_pown_cr` (`CR/FnN.lean`, the C function `pown_core_cr`):

* `|n| ≤ 2^53`: `pow`'s core `pow_core_cr` on `(|x|, (double)n)`, exact, so the theorems of `pow` apply (`pcMagW_cr`), and `pow_tmd` for `-180 ≤ n ≤ 13113`;
* otherwise: `th`, `tl` from the split as in `p0`, then `pow`'s steps from `th`, `tl` on (`pcBody_cr` in `CR/Core.lean`, which takes any `th`, `tl` within `pow`'s bounds), and the cold `pown_accurate(W, n, ax, nh, nl)`, which runs `pow_accurate_int`, with no mid path, on `Y = |n|`, `E = 1075` (`+2048` for `n < 0`), so `y = ±Y·2^(E mod 2048 - 1075)` (`paAccYE_spec`).

For `|n| > 2^53` and `x ≠ ±1`, `|log2 |x|| > 2^-53`, so `x^n` is far out of range unless `|x|` is within about `2^11·2^-53` of 1. `pown_accurate` fails when the accurate path cannot decide, reporting `(|x|, nh, nl)`, so that `n = nh + nl` exactly. As for `pow`, no search covers any `n` outside `-180 ≤ n ≤ 13113`, where a run may fail too. `pownCR_exact` (`CR/SpecN.lean`): a run that does not fail returns `RN(x^n)`, with no axiom; `pownCR_noFail`: no run with `-180 ≤ n ≤ 13113` fails, by `pow_tmd`. The family's promise (`PownSpec64CR`, `PownSpec64F` in `Pow/Spec.lean`) states both, and `Family.mayFail` lets the printer accept a program that can fail without a proof that no run fails.

## Without FMA

Without FMA (`-DMATHRI_NO_FMA`, or a target without the instruction), every tier runs the kernels of [Programs with FMA](#programs-with-fma) with each FMA replaced, in front of the FMA-free program behind them (`Mathri/Pow/F64/NoFma.lean`). The definitions and theorems of the kernels take `nf`, `true` for these variants, and give the FMA programs for `false`:

* a product and a sum stand for an FMA (`ma` in `Ma.lean`, `ma_err`), but where the FMA is exact or gives the error of a product;
* `r = z·R - 1` stays exact: `R` has 9 bits after the point, so `z` split into its high 26 bits and the rest gives two exact products (`spR`, `spR_val`);
* the errors of `r·C1` and `y·sh` are Dekker's products (`pdTP`), equal to the FMA's (`pe_eq` in `CR/FastOps.lean`, `fsMul_spec'`);
* the kernel of `_cr`, `_in` and `_p0` is then within `9.9·2^-53·|tl| + 2.25·2^-62` of `2^X` relatively, against `7.8` and `1.49` with FMA (`kE` in `CR/FastExp.lean`), and the widths of the tests of `_cr` and `_in` are larger to match (`fse`, `fseIn`, `Mathri/F64/NbrWN.lean`). `T·q` is rounded before it is added to `T`, so it must not be subnormal: `_p0` takes `|t| < 1000` instead of 1020. `_cr` takes `|t| < 896` and returns `T + T·(q + e)`, one of the two sums its test found equal: `T·q` itself may be subnormal, and would raise an underflow that the result does not have. `tests/flags_sample.c` and a comparison of flags check this; the theorems do not speak of flags;
* `_p12` keeps its bound with `|t| < 700` for `|y| ≥ 1536` instead of 768, and `_p25` as it is (`tier12n_ok`, `tier25n_ok`).

On the x86-64 machine of [Timings](#timings), for `-march=x86-64-v2`, on the inputs of `tests/bench_table.c`, the scalar `_p12` and `_p25` take 0.26 to 0.32 of the throughput time of the former `_p0`, which served their names before, and the scalar `_p0`, `_cr` and `_in` 0.57 to 0.70 of their former times in latency and throughput. Inputs with a result near overflow or underflow, or with a tiny `|y|`, can take longer than before, up to about 1.4 times.

The programs behind them are those with FMA with each FMA replaced (`Mathri/Pow/F64/Ops.lean`; the definitions take `nf`, `true` for these variants, and `P0/Inst.lean`, `CR/Inst.lean` certify both, with the cores `pow_core_nofma`, `pow_core_cr_nofma`, `pown_core_nofma` and `pown_core_cr_nofma`):

* the three exact products of log2's kernel (`zl`, `ul`, `tl`) and `y·hn - th` (`pown`: `nh·hn - th0`) by Dekker's product (`Mathri/F64/TwoProd.lean`, `dkP`): the factors split into halves of 26 bits by rounding their words, `((ah·bh - p) + (ah·bl + al·bh)) + al·bl`. It is exact for factors from `2^-484` to `2^500` (`dkP_spec`), so log2's kernel keeps its proof (`Mathri.Log2.l64BodyP_ok`, for any product error that is exact there) and its bound `37·2^-69`; with a factor below `2^-484`, `y·hn - th` is off by less than `2^-300` (`dkP_near`), inside the `2^-94` the proof of `pd_tl` allows for the FMA's rounding;
* exp2's kernel is its FMA-free one ([exp2.md](exp2.md#without-fma), `e64nKer`), which keeps `37·2^-69`;
* `fl' = RN(RN(k·c) + fl)` and Ziv's width `E = RN(RN(|th|·2^-63) + 2^-62)` round twice (`pdMA_spec`: within `u·|ab + c| + 2u·|ab| + 2^-199`). The second rounding adds less than `2^-87` relatively to `fl'`, inside the margin of `pd_real` (`54·2^-69`, against `55·2^-69` taken), and lowers `E` by at most `2u·E`, inside the margin of the test (`pcFast_gen`).

The proofs are the FMA programs', on `nf` (`pdLK_main`, `pdEK_spec`, `pdTP_spec`, `pdMA_spec` state each operation's bound for both). The mid path is a program of its own, `pow_mid_nofma` (`paMidNIR`): `ddLog2N`, `ddRoundWN` and Dekker's product, exact here since `|y| ≥ 2^-60` and `|log2 x| ≥ 2^-53` for `x ≠ 1`, within the bounds of the FMA one (`paMidN_spec`, `paMidInN_spec`). The integer and exact paths are integer programs, shared.

The FMA-free programs passed the same tests as with FMA (`tests/random_pow64.c` with CORE-MATH's `pow.wc`, 13,466,190 pairs each for `pow` and `powr`, `p0` and `cr`; `tests/random_pown64.c`, 14,000,304 pairs each for `pown`), with 0 bad and no run failing. That was before the kernels; [Tests](#tests) has those of the present programs.

## The interval versions and the directed modes

`mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` (`Mathri/Pow/F64/IN/`, axiom `Mathri.TMD.pow_in_tmd`) return, where a run does not fail, `[lo, hi]` with `lo ≤ x^y ≤ hi`, `lo = hi` exactly when `x^y` is a binary64, and no finite binary64 strictly between (`PowSpec64In`, `PowrSpec64In`, `PownSpec64In` in `Pow/Spec.lean`, with `Mathri.F64.EnclX`). Above the largest finite value the ends are `[0x1.fffffffffffffp1023, +∞]`, below the least subnormal `[+0, 0x1p-1074]`, negated and swapped for a negative `x^y`. Every other input gives Annex F's value at both ends. In round-down, round-up and round-toward-zero, `mathri_pow_cr` and `mathri_powr_cr` (`Mathri.Dir64Of2F` in `Promise/Dir64F.lean`, `dirs64Of2F` in `Registry.lean`) return the end the mode selects, or abort where the interval version fails,, with the exception flags taken from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIRN2` in `c/internal.h`: `pow_cr` holds a failing node).

The neighbour test of [Programs with FMA](#programs-with-fma) answers first. The program behind it is the following. The core (`pcMagInWIR`, `IN/Fn.lean`) is that of `pow_cr` with the ends of `|x|^y` as one word `m` (`InN64`, `Mathri/F64/EndsW.lean`): `[m, m + 1]`, or `[L, L]` for `m = L + 2^63`, or `[largest finite, +∞]` for `m = 0x7ff0000000000000`:

    y = 1                     → [|x|, |x|]
    |y| ≥ 2^64                → [1, 1] for |x| = 1, else [largest finite, +∞] or [0, 2^-1074]
    |y| < 2^-70               → [1, 1] for |x| = 1, else [1, 1⁺] or [1⁻, 1] by the sign of y·log|x|
    th ≥ 1025                 → [largest finite, +∞]
    th ≤ -1076                → [0, 2^-1074]
    -1021 < th < 1023         → the fast path, when its test passes
    otherwise                 → pow_accurate_in_word(W, wy, ax, y)

The fast path (`IN/Fast.lean`, `pcFastIn_spec`) computes `y' = th' + fl'` and the error `d = (th' - y') + fl'` of that sum as `pow_cr`'s; where `RN(th'·E) < |d|`, with `pow_cr`'s width `E`, no binary64 lies between `2^(y·log2 a - ie)` and `y'`, so the word of `y'` scaled by `2^ie` (less one for a negative `d`) gives the cell (`inFast_encl`). The test never passes on an exact `x^y`, which takes the accurate path (about 2 µs on a Zen 5); `y = 1`, which `pown(x, 1)` makes common, is answered first. The accurate path, `pow_accurate_in`, is `pow_cr`'s: the mid path (`ddRoundInW`), then the integer path up to its 256-bit `R` (`IN/AccOut.lean`): `2^256 + R ± paEU` truncated to the output's bits; the same cell from both means `x^y` lies strictly inside it, two cells mean a binary64 `z` lies within `2^-248·x^y` (`paOutIn_near`). Then the exact check `pow_exact_in` (`IN/Exact.lean`, `pxvIR`) decides with integers whether `x^y = z`, as `pow_cr`'s exact path decides a midpoint ([The exact path](#the-exact-path), the same stripped forms of `x` and `y`, roots and power): if so the run returns `z` at both ends (`pxv_sound`, `IN/ExactSound.lean`), and otherwise it fails. A run that returns encloses `x^y` with no axiom (`pcAcIn_in`, `IN/AccCall.lean`).

`pow_in_tmd` (`IN/TMD.lean`) is `pow_tmd` with binary64 numbers in place of the midpoints, on the same exponents (the searches look for both): for an integer `n` with `-180 ≤ n ≤ -3` or `4 ≤ n ≤ 13113`, no finite binary64 lies within `2^-248·x^n` of `x^n` unless `x^n` is that binary64. It serves only to prove that no run with such a `y` fails (`pcAcIn_nf`): where `x^n` is a binary64, the exact check finds it (`pxv_complete`, `IN/ExactMid.lean`); elsewhere the axiom keeps the accurate path from two cells. The exponents `-3 ≤ n ≤ 4` need no search (`zpow_far54`). `tools/tmd_pow64.c in` checks the same 327,418 inputs as the audit of `pow_tmd`; 18,685 are binary64 numbers, and the closest of the others is `0x1.290eb7bcc6a0ep+0^3995`, at `2^-116.78·x^n`, 131 bits from the bound.

`mathri_pown_in` runs `pow_in`'s core on `(|x|, (double)n)` for `|n| ≤ 2^53`, exact check included. For `|n| > 2^53` it runs the interval accurate path on `Y = |n|`, `E = 1075` (`+2048` for `n < 0`), as `pown_cr` does, and fails (`mathri_fail`) where that path cannot decide (`IN/FnN.lean`, `IN/SpecN.lean`). `|x| = 1` gives `[1, 1]` there first. `PownSpec64In` states that a run that does not fail encloses `x^n` strictly, and that no run with `-180 ≤ n ≤ 13113` fails; `PowSpec64In` and `PowrSpec64In` state the same for `pow_in` and `powr_in` with `y` such an integer (`InFamily.mayFail`).

In round-down, round-up and round-toward-zero, `mathri_pown_cr` returns the end of `mathri_pown_in` the mode selects (`Mathri.Dir64N` in `Promise.lean`, `dirs64N` in `Registry.lean`; `MATHRI_RM_DIRNI2` in `c/internal.h`), as `mathri_pow_cr` does. `Dir64N.isRound` and `Dir64Of2F.isRound` hold on every run of the interval version that does not fail, so for an integer exponent from -180 to 13113 in every mode under `pow_in_tmd`. Elsewhere a call that returns is correctly rounded; it may abort (`mathri_fail`, under the name of the interval version), as in round-to-nearest. The overflow flag for an odd `|n| > 2^53` past the largest finite value is raised without a test (`Mathri.Emit.Library.dirOverflow`): `|x|^n` would have to lie within a factor `1 + 2^-53` of `2^1024`.

The shells are those of `pow`, `powr` and `pown` run around each end (`IN/Shell.lean`, `Mathri/Pow/IN/Sel.lean`), as for binary32. Without FMA the core is the FMA-free one of `pow_cr`, and the theorems take `nf` as there.

## Tests

`tests/random_pow64.c` (`-DPOWR` for `powr`) checks a program against MPFR on random and aimed pairs: `x < 0` with integer `y`, `x` near 1 with huge `y`, exact results, subnormal and overflowing results, and special words. `tests/random_pown64.c` does the same for `pown`, with `n` of 64 random bits, `n` aimed inside the range for `x` near 1 and `|n| > 2^53`, and `n` near `±2^53`.

`mathri_pow_cr` and `mathri_powr_cr` returned `RN(x^y)` bit for bit on each of 10,455,408 pairs (`tools/check_c64.py`), and on the 1,003,594 pairs of CORE-MATH's `pow.wc` with `x`, `-x` and `-y` (`./random_pow64 N pow.wc`), with no run failing; `mathri_pow_p0` and `mathri_powr_p0` stayed within an ulp on the same pairs. `mathri_pown_cr` returned `RN(x^n)` bit for bit on 14,000,304 pairs of `tests/random_pown64.c` (2,000,000 of them with `|n| > 2^53` and `x^n` inside the range), with no run failing, and `mathri_pown_p0` stayed within an ulp on them. All six pass the SPMD, rounding-mode and flag tests.

With the fast path and the double-double stage above, on the C of the emitter compiled for x86-64 with FMA: `mathri_pow_cr` and `mathri_powr_cr` on 3,563,136 and 5,535,694 tests against MPFR, `mathri_pown_cr` on 7,000,304 pairs, no result wrong and no run failing; `mathri_pow_cr` equal to CORE-MATH's `cr_pow` on 30,000,000 random pairs and on the 1,003,595 pairs of `pow.wc`. The C prototype of the design (`tests/proto/pow.c`, `check_pow.c`) measures the errors of both stages against their widths: at most 0.41 for the fast path and 0.08 for the double-double stage, on 2,000,000 pairs.

On the generated `c/` (clang, AVX-512), all three pass `tests/random_pow64.c` and `random_pown64.c` with `-DMATHRI_TEST_DIR` (round-down, round-up and round-toward-zero too), `tests/rmode.c`, `tests/flags_sample.c`, and `tests/vec2.c` at x2, x4 and x8.

The programs of [Programs with FMA](#programs-with-fma), on the C of the emitter compiled for x86-64 with FMA: against MPFR, on 3,000,000 adversarial pairs each, `_p0` of `pow`, `powr` and `pown` stayed within 0.5285 ulp (0.75 for results next to and below `2^-1022`, which are rounded twice) and `_in` gave the strict enclosure every time; `_p12` stayed within `2^11.1` ulp and `_p25` within `2^24`, results next to both ends of the range included. Their x2 and x4 versions return the scalar bits, special values included; they pass `tests/rmode.c`. `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel takes as beyond the range, which only `_cr` promises, so `tests/flags_sample.c` reports it.

The programs of [Without FMA](#without-fma), on the C of the emitter compiled for x86-64-v2: `_cr` equal to the program behind it on 12,000,000 inputs each, special values, powers of two and overflow, underflow, invalid and divide-by-zero flags included, and `_in` on 2,000,000; against MPFR, `tests/random_pow64.c` and `random_pown64.c` found nothing wrong for any accuracy, nor for `_cr` in the directed modes (`-DMATHRI_TEST_DIR`). They pass `tests/rmode.c`, and `_cr` passes `tests/flags_sample.c`.
