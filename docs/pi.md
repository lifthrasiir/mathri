# `mathri_sinpi_*`, `mathri_cospi_*`, `mathri_tanpi_*`: binary64 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `__sinpi` | [-π/2, π/2] | 46.3 / 19.3 | 46.4 / 19.4 | 46.4 / 19.6 | 46.4 / 19.4 |
| | All (log-uniform) | 42.7 / 17.8 | 42.6 / 17.8 | 42.7 / 17.7 | 42.6 / 17.8 |
| CORE-MATH `sinpi` | [-π/2, π/2] | 70.3 / 17.5 | 70.4 / 17.6 | 70.3 / 17.5 | 70.3 / 17.6 |
| | All (log-uniform) | 30.5 / 21.6 | 30.6 / 21.6 | 30.6 / 21.6 | 30.6 / 21.6 |
| GSL `gsl_sf_sin_pi` | [-π/2, π/2] | 104 / 57.9 | 104 / 57.3 | 104 / 57.4 | 104 / 56.3 |
| | All (log-uniform) | 74.3 / 32.4 | 73.7 / 31.6 | 74.4 / 32.2 | 74.0 / 31.3 |
| `mathri_sinpi_cr` | [-π/2, π/2] | 40.9 / 8.6<br>(46.0 / 13.4) | 154 / 154<br>(160 / 160) | 154 / 155<br>(161 / 161) | 168 / 168<br>(174 / 175) |
| | All (log-uniform) | 37.3 / 24.9<br>(37.3 / 24.6) | 147 / 146<br>(150 / 146) | 146 / 147<br>(148 / 147) | 155 / 156<br>(156 / 156) |
| `mathri_sinpi_cr_x2` | [-π/2, π/2] | 53.6 / 9.7<br>(58.0 / 12.9) | 168 / 84.7<br>(174 / 89.2) | 168 / 84.6<br>(174 / 89.8) | 170 / 84.3<br>(176 / 88.8) |
| | All (log-uniform) | 72.6 / 28.2<br>(72.0 / 27.3) | 172 / 86.4<br>(174 / 87.1) | 172 / 86.3<br>(174 / 86.7) | 179 / 89.0<br>(179 / 89.1) |
| `mathri_sinpi_cr_x4` | [-π/2, π/2] | 83.5 / 9.5<br>(91.0 / 12.6) | 222 / 52.9<br>(233 / 55.4) | 224 / 53.0<br>(233 / 55.7) | 233 / 56.1<br>(244 / 58.4) |
| | All (log-uniform) | 139 / 29.3<br>(144 / 29.6) | 264 / 63.0<br>(267 / 63.7) | 265 / 63.2<br>(268 / 63.9) | 275 / 66.2<br>(278 / 66.8) |
| `mathri_sinpi_cr_x8` | [-π/2, π/2] | 99.7 / 9.3<br>(129 / 12.8) | 267 / 32.4<br>(301 / 36.7) | 269 / 32.5<br>(303 / 36.8) | 284 / 34.1<br>(316 / 38.1) |
| | All (log-uniform) | 276 / 32.5<br>(278 / 32.9) | 416 / 51.2<br>(419 / 51.5) | 418 / 51.4<br>(422 / 51.8) | 431 / 52.8<br>(432 / 53.0) |
| `mathri_sinpi_p0` | [-π/2, π/2] | 39.9 / 7.0<br>(44.3 / 9.3) | 122 / 124<br>(127 / 127) | 122 / 124<br>(127 / 126) | 122 / 124<br>(127 / 127) |
| | All (log-uniform) | 25.5 / 19.3<br>(26.3 / 21.4) | 109 / 108<br>(111 / 110) | 108 / 109<br>(111 / 111) | 109 / 108<br>(112 / 110) |
| `mathri_sinpi_p0_x2` | [-π/2, π/2] | 52.0 / 7.6<br>(53.2 / 9.5) | 138 / 69.6<br>(137 / 69.8) | 138 / 69.6<br>(137 / 70.3) | 138 / 69.6<br>(137 / 70.1) |
| | All (log-uniform) | 56.7 / 23.3<br>(58.4 / 24.1) | 142 / 72.9<br>(142 / 72.2) | 143 / 72.9<br>(142 / 72.2) | 142 / 72.9<br>(142 / 72.5) |
| `mathri_sinpi_p0_x4` | [-π/2, π/2] | 79.6 / 7.5<br>(82.1 / 9.2) | 176 / 41.2<br>(175 / 40.3) | 176 / 41.0<br>(176 / 40.0) | 176 / 40.9<br>(174 / 40.8) |
| | All (log-uniform) | 124 / 25.7<br>(126 / 26.6) | 221 / 51.9<br>(222 / 52.3) | 221 / 51.8<br>(222 / 52.2) | 221 / 51.9<br>(222 / 52.4) |
| `mathri_sinpi_p0_x8` | [-π/2, π/2] | 95.0 / 7.6<br>(106 / 8.9) | 195 / 23.5<br>(206 / 24.8) | 195 / 23.5<br>(205 / 24.5) | 195 / 23.6<br>(206 / 24.6) |
| | All (log-uniform) | 244 / 28.7<br>(254 / 30.1) | 348 / 42.4<br>(358 / 43.9) | 348 / 42.3<br>(357 / 43.7) | 348 / 42.3<br>(357 / 43.9) |
| `mathri_sinpi_p2` | [-π/2, π/2] | 45.1 / 5.5<br>(54.4 / 7.7) | 128 / 128<br>(138 / 139) | 128 / 128<br>(138 / 141) | 128 / 128<br>(137 / 139) |
| | All (log-uniform) | 25.8 / 18.9<br>(26.3 / 19.6) | 109 / 109<br>(110 / 110) | 109 / 109<br>(110 / 110) | 109 / 108<br>(110 / 110) |
| `mathri_sinpi_p2_x2` | [-π/2, π/2] | 37.2 / 3.9<br>(46.6 / 5.0) | 124 / 62.8<br>(132 / 67.0) | 124 / 62.1<br>(132 / 67.5) | 124 / 62.1<br>(132 / 67.6) |
| | All (log-uniform) | 46.1 / 16.7<br>(41.8 / 14.8) | 128 / 64.0<br>(124 / 62.0) | 127 / 63.9<br>(124 / 62.0) | 128 / 63.9<br>(124 / 62.1) |
| `mathri_sinpi_p2_x4` | [-π/2, π/2] | 62.3 / 4.5<br>(71.2 / 5.8) | 153 / 35.3<br>(165 / 38.4) | 153 / 35.3<br>(165 / 38.2) | 153 / 35.4<br>(165 / 38.3) |
| | All (log-uniform) | 68.5 / 8.7<br>(66.0 / 8.6) | 159 / 36.5<br>(154 / 35.2) | 159 / 36.5<br>(154 / 35.2) | 159 / 36.5<br>(153 / 35.1) |
| `mathri_sinpi_p2_x8` | [-π/2, π/2] | 64.8 / 4.4<br>(81.0 / 6.0) | 165 / 19.4<br>(187 / 22.4) | 165 / 19.4<br>(188 / 22.5) | 166 / 19.3<br>(189 / 22.5) |
| | All (log-uniform) | 85.5 / 7.3<br>(90.5 / 7.5) | 186 / 22.2<br>(187 / 22.1) | 186 / 22.1<br>(187 / 22.1) | 186 / 22.1<br>(187 / 22.1) |
| `mathri_sinpi_p2_row` | [-π/2, π/2] | 33.8 / 6.0<br>(—) | 116 / 116<br>(—) | 116 / 116<br>(—) | 116 / 116<br>(—) |
| | All (log-uniform) | 25.2 / 18.9<br>(—) | 108 / 108<br>(—) | 108 / 108<br>(—) | 109 / 108<br>(—) |
| `mathri_sinpi_p3` | [-π/2, π/2] | 42.3 / 5.0<br>(46.3 / 6.6) | 125 / 125<br>(131 / 132) | 125 / 126<br>(131 / 131) | 125 / 125<br>(131 / 132) |
| | All (log-uniform) | 25.4 / 19.2<br>(25.6 / 19.8) | 108 / 107<br>(109 / 108) | 109 / 107<br>(109 / 108) | 109 / 107<br>(109 / 108) |
| `mathri_sinpi_p3_x2` | [-π/2, π/2] | 33.9 / 3.5<br>(39.3 / 4.5) | 119 / 60.1<br>(124 / 62.5) | 119 / 60.0<br>(124 / 62.5) | 119 / 60.0<br>(124 / 62.5) |
| | All (log-uniform) | 46.3 / 16.5<br>(41.3 / 14.7) | 127 / 63.5<br>(123 / 61.7) | 127 / 63.6<br>(123 / 61.6) | 127 / 63.7<br>(123 / 61.6) |
| `mathri_sinpi_p3_x4` | [-π/2, π/2] | 58.0 / 4.3<br>(63.4 / 5.1) | 149 / 34.3<br>(157 / 36.1) | 149 / 34.5<br>(156 / 36.1) | 149 / 34.5<br>(157 / 35.9) |
| | All (log-uniform) | 68.4 / 8.8<br>(64.8 / 8.5) | 159 / 36.4<br>(153 / 34.7) | 159 / 36.4<br>(153 / 34.7) | 159 / 36.5<br>(152 / 34.7) |
| `mathri_sinpi_p3_x8` | [-π/2, π/2] | 60.6 / 4.1<br>(67.8 / 5.1) | 159 / 18.9<br>(178 / 20.8) | 160 / 19.0<br>(175 / 20.5) | 161 / 19.1<br>(177 / 20.8) |
| | All (log-uniform) | 85.3 / 7.2<br>(85.9 / 7.2) | 187 / 21.9<br>(181 / 21.3) | 186 / 21.9<br>(181 / 21.4) | 186 / 21.8<br>(181 / 21.3) |
| `mathri_sinpi_p7_row` | [-π/2, π/2] | 31.4 / 5.0<br>(—) | 113 / 114<br>(—) | 114 / 115<br>(—) | 114 / 114<br>(—) |
| | All (log-uniform) | 24.8 / 19.2<br>(—) | 108 / 107<br>(—) | 108 / 107<br>(—) | 108 / 107<br>(—) |
| `mathri_sinpi_p25_row` | [-π/2, π/2] | 31.4 / 5.0<br>(—) | 114 / 114<br>(—) | 114 / 114<br>(—) | 114 / 114<br>(—) |
| | All (log-uniform) | 24.8 / 19.1<br>(—) | 108 / 106<br>(—) | 108 / 106<br>(—) | 108 / 106<br>(—) |
| `mathri_sinpi_p26` | [-π/2, π/2] | 40.3 / 5.0<br>(44.2 / 5.0) | 125 / 124<br>(129 / 129) | 124 / 124<br>(129 / 129) | 125 / 124<br>(129 / 129) |
| | All (log-uniform) | 25.5 / 19.4<br>(25.7 / 19.5) | 109 / 108<br>(109 / 109) | 109 / 109<br>(109 / 109) | 109 / 108<br>(109 / 109) |
| `mathri_sinpi_p26_x2` | [-π/2, π/2] | 32.3 / 3.0<br>(35.7 / 3.5) | 117 / 58.5<br>(122 / 62.1) | 118 / 59.6<br>(122 / 62.0) | 117 / 58.6<br>(122 / 62.1) |
| | All (log-uniform) | 40.7 / 14.6<br>(41.1 / 14.6) | 123 / 61.5<br>(125 / 62.7) | 123 / 61.4<br>(125 / 62.7) | 123 / 61.5<br>(125 / 62.8) |
| `mathri_sinpi_p26_x4` | [-π/2, π/2] | 56.1 / 3.7<br>(60.8 / 4.1) | 149 / 34.1<br>(154 / 35.5) | 149 / 34.6<br>(154 / 35.4) | 149 / 34.2<br>(154 / 35.5) |
| | All (log-uniform) | 63.0 / 8.2<br>(63.4 / 8.1) | 152 / 34.8<br>(152 / 34.9) | 152 / 34.7<br>(152 / 34.7) | 152 / 34.8<br>(152 / 34.8) |
| `mathri_sinpi_p26_x8` | [-π/2, π/2] | 58.6 / 3.6<br>(64.1 / 4.0) | 155 / 18.4<br>(167 / 20.0) | 155 / 18.2<br>(167 / 19.2) | 156 / 18.6<br>(167 / 19.9) |
| | All (log-uniform) | 80.0 / 6.5<br>(82.0 / 6.8) | 177 / 22.0<br>(180 / 21.2) | 177 / 20.5<br>(180 / 21.2) | 177 / 20.5<br>(180 / 21.2) |
| `mathri_sinpi_in` | [-π/2, π/2] | 47.0 / 14.1<br>(54.9 / 18.7) | 140 / 140<br>(143 / 143) | 140 / 140<br>(143 / 143) | 140 / 140<br>(143 / 143) |
| | All (log-uniform) | 44.3 / 27.8<br>(45.0 / 26.9) | 132 / 130<br>(133 / 132) | 132 / 130<br>(133 / 132) | 131 / 130<br>(133 / 132) |
| `mathri_sinpi_in_x2` | [-π/2, π/2] | 65.7 / 15.0<br>(70.3 / 19.0) | 164 / 84.1<br>(171 / 87.7) | 164 / 84.0<br>(171 / 87.7) | 164 / 84.1<br>(172 / 87.8) |
| | All (log-uniform) | 80.5 / 30.0<br>(81.0 / 29.2) | 168 / 84.9<br>(170 / 85.5) | 168 / 84.7<br>(169 / 85.5) | 168 / 84.7<br>(169 / 85.3) |
| `mathri_sinpi_in_x4` | [-π/2, π/2] | 104 / 15.0<br>(114 / 19.2) | 200 / 50.0<br>(210 / 52.6) | 199 / 50.0<br>(210 / 52.6) | 200 / 49.9<br>(210 / 52.7) |
| | All (log-uniform) | 153 / 32.4<br>(154 / 31.9) | 243 / 60.5<br>(246 / 61.3) | 243 / 60.5<br>(246 / 61.1) | 243 / 60.4<br>(246 / 61.2) |
| `mathri_sinpi_in_x8` | [-π/2, π/2] | 139 / 15.1<br>(175 / 19.7) | 247 / 31.3<br>(282 / 35.2) | 248 / 31.4<br>(281 / 35.1) | 248 / 31.4<br>(282 / 35.0) |
| | All (log-uniform) | 302 / 36.4<br>(301 / 36.0) | 396 / 49.9<br>(398 / 50.1) | 396 / 49.8<br>(398 / 50.1) | 395 / 49.7<br>(399 / 50.0) |
| Apple `__cospi` | [-π/2, π/2] | 47.0 / 19.9 | 46.9 / 19.9 | 47.0 / 19.9 | 47.0 / 20.0 |
| | All (log-uniform) | 33.3 / 17.7 | 33.3 / 17.6 | 33.2 / 17.7 | 33.2 / 17.6 |
| CORE-MATH `cospi` | [-π/2, π/2] | 71.7 / 18.4 | 71.9 / 18.4 | 71.8 / 18.4 | 71.9 / 18.4 |
| | All (log-uniform) | 22.6 / 19.7 | 22.4 / 19.6 | 22.5 / 19.7 | 22.4 / 19.6 |
| GSL `gsl_sf_cos_pi` | [-π/2, π/2] | 116 / 60.2 | 116 / 59.5 | 117 / 59.5 | 117 / 59.7 |
| | All (log-uniform) | 69.0 / 33.4 | 68.9 / 32.8 | 68.7 / 33.9 | 68.6 / 33.1 |
| `mathri_cospi_cr` | [-π/2, π/2] | 42.9 / 8.6<br>(48.8 / 13.3) | 157 / 157<br>(161 / 163) | 157 / 157<br>(162 / 164) | 166 / 167<br>(173 / 174) |
| | All (log-uniform) | 26.3 / 21.1<br>(27.0 / 22.1) | 149 / 147<br>(150 / 148) | 149 / 148<br>(150 / 150) | 149 / 150<br>(151 / 152) |
| `mathri_cospi_cr_x2` | [-π/2, π/2] | 56.1 / 9.9<br>(60.3 / 13.0) | 169 / 85.5<br>(173 / 87.5) | 169 / 85.3<br>(173 / 87.4) | 172 / 86.8<br>(175 / 86.9) |
| | All (log-uniform) | 59.5 / 23.2<br>(61.4 / 23.9) | 179 / 89.9<br>(181 / 91.0) | 179 / 89.8<br>(180 / 90.8) | 186 / 92.4<br>(189 / 93.5) |
| `mathri_cospi_cr_x4` | [-π/2, π/2] | 87.9 / 9.7<br>(94.2 / 12.6) | 219 / 52.4<br>(236 / 55.9) | 222 / 52.8<br>(237 / 56.4) | 234 / 55.1<br>(247 / 59.0) |
| | All (log-uniform) | 121 / 25.1<br>(135 / 27.9) | 297 / 70.9<br>(303 / 72.3) | 298 / 71.2<br>(303 / 72.6) | 307 / 74.1<br>(313 / 75.8) |
| `mathri_cospi_cr_x8` | [-π/2, π/2] | 113 / 10.0<br>(130 / 13.0) | 274 / 32.8<br>(302 / 36.6) | 272 / 32.8<br>(303 / 36.8) | 284 / 34.2<br>(316 / 37.8) |
| | All (log-uniform) | 247 / 29.1<br>(262 / 31.2) | 499 / 61.3<br>(503 / 62.2) | 499 / 61.5<br>(506 / 62.4) | 511 / 62.6<br>(519 / 63.6) |
| `mathri_cospi_p0` | [-π/2, π/2] | 40.7 / 7.2<br>(46.3 / 9.3) | 123 / 123<br>(129 / 129) | 123 / 123<br>(129 / 130) | 123 / 123<br>(129 / 130) |
| | All (log-uniform) | 26.1 / 19.1<br>(27.3 / 21.1) | 111 / 112<br>(114 / 113) | 111 / 112<br>(114 / 112) | 111 / 112<br>(114 / 112) |
| `mathri_cospi_p0_x2` | [-π/2, π/2] | 55.0 / 7.9<br>(55.6 / 9.7) | 139 / 70.7<br>(141 / 72.0) | 139 / 70.7<br>(141 / 72.4) | 139 / 70.7<br>(141 / 72.1) |
| | All (log-uniform) | 59.3 / 22.2<br>(60.3 / 23.2) | 144 / 73.7<br>(146 / 74.3) | 144 / 73.4<br>(146 / 74.1) | 144 / 73.5<br>(146 / 74.2) |
| `mathri_cospi_p0_x4` | [-π/2, π/2] | 85.2 / 7.8<br>(87.3 / 9.3) | 175 / 41.4<br>(176 / 42.0) | 175 / 41.5<br>(176 / 42.0) | 176 / 41.4<br>(176 / 42.0) |
| | All (log-uniform) | 124 / 25.0<br>(126 / 26.1) | 220 / 51.7<br>(220 / 51.7) | 220 / 51.7<br>(220 / 51.6) | 220 / 51.6<br>(220 / 51.8) |
| `mathri_cospi_p0_x8` | [-π/2, π/2] | 97.6 / 8.2<br>(108 / 9.3) | 196 / 23.4<br>(203 / 24.5) | 195 / 23.2<br>(203 / 24.6) | 195 / 23.3<br>(204 / 24.6) |
| | All (log-uniform) | 242 / 28.5<br>(253 / 29.9) | 346 / 42.1<br>(359 / 44.0) | 346 / 42.2<br>(359 / 44.1) | 346 / 42.3<br>(358 / 44.0) |
| `mathri_cospi_p2` | [-π/2, π/2] | 49.3 / 6.1<br>(58.5 / 8.2) | 129 / 129<br>(141 / 141) | 130 / 130<br>(140 / 140) | 129 / 129<br>(141 / 141) |
| | All (log-uniform) | 22.5 / 19.1<br>(23.0 / 19.7) | 108 / 106<br>(108 / 107) | 108 / 106<br>(108 / 108) | 108 / 106<br>(109 / 107) |
| `mathri_cospi_p2_x2` | [-π/2, π/2] | 41.1 / 3.8<br>(50.5 / 5.3) | 123 / 62.5<br>(133 / 67.5) | 123 / 62.5<br>(133 / 67.1) | 123 / 62.6<br>(133 / 67.6) |
| | All (log-uniform) | 47.0 / 16.3<br>(41.0 / 14.7) | 127 / 63.7<br>(124 / 61.9) | 127 / 63.6<br>(124 / 62.1) | 127 / 63.5<br>(124 / 62.0) |
| `mathri_cospi_p2_x4` | [-π/2, π/2] | 63.4 / 4.6<br>(73.8 / 6.0) | 153 / 35.3<br>(166 / 38.9) | 153 / 35.3<br>(166 / 38.8) | 153 / 35.3<br>(166 / 38.8) |
| | All (log-uniform) | 69.1 / 8.6<br>(65.5 / 8.3) | 159 / 36.6<br>(155 / 35.7) | 159 / 36.5<br>(155 / 35.7) | 159 / 36.7<br>(155 / 35.7) |
| `mathri_cospi_p2_x8` | [-π/2, π/2] | 65.1 / 4.4<br>(80.0 / 5.6) | 170 / 20.2<br>(174 / 20.7) | 170 / 19.9<br>(178 / 21.2) | 170 / 20.1<br>(174 / 20.8) |
| | All (log-uniform) | 87.7 / 7.6<br>(87.3 / 7.4) | 188 / 22.0<br>(186 / 22.1) | 188 / 22.0<br>(188 / 22.8) | 188 / 22.0<br>(186 / 22.1) |
| `mathri_cospi_p2_row` | [-π/2, π/2] | 34.1 / 6.0<br>(—) | 117 / 117<br>(—) | 117 / 117<br>(—) | 117 / 117<br>(—) |
| | All (log-uniform) | 22.0 / 19.0<br>(—) | 107 / 106<br>(—) | 107 / 106<br>(—) | 107 / 105<br>(—) |
| `mathri_cospi_p3` | [-π/2, π/2] | 46.5 / 5.3<br>(53.7 / 7.1) | 127 / 127<br>(136 / 136) | 127 / 127<br>(136 / 137) | 127 / 127<br>(135 / 138) |
| | All (log-uniform) | 22.3 / 19.0<br>(22.9 / 19.8) | 107 / 106<br>(108 / 107) | 107 / 106<br>(108 / 107) | 107 / 106<br>(108 / 107) |
| `mathri_cospi_p3_x2` | [-π/2, π/2] | 38.8 / 3.5<br>(44.8 / 4.6) | 122 / 60.5<br>(131 / 65.6) | 124 / 60.5<br>(128 / 65.5) | 124 / 60.5<br>(131 / 65.6) |
| | All (log-uniform) | 47.0 / 16.3<br>(40.7 / 14.6) | 127 / 63.7<br>(124 / 61.8) | 127 / 63.9<br>(124 / 61.9) | 127 / 63.8<br>(124 / 61.8) |
| `mathri_cospi_p3_x4` | [-π/2, π/2] | 59.2 / 4.1<br>(68.2 / 5.0) | 151 / 34.7<br>(158 / 37.6) | 151 / 34.8<br>(159 / 36.7) | 151 / 34.1<br>(158 / 37.3) |
| | All (log-uniform) | 68.3 / 8.5<br>(65.4 / 8.4) | 158 / 36.4<br>(154 / 35.4) | 158 / 36.6<br>(155 / 35.4) | 158 / 36.4<br>(153 / 35.6) |
| `mathri_cospi_p3_x8` | [-π/2, π/2] | 61.4 / 4.0<br>(74.4 / 4.7) | 160 / 19.0<br>(173 / 21.0) | 161 / 19.0<br>(173 / 20.9) | 160 / 18.6<br>(171 / 21.0) |
| | All (log-uniform) | 87.5 / 7.4<br>(87.6 / 7.2) | 187 / 22.1<br>(182 / 21.4) | 187 / 22.1<br>(182 / 21.3) | 187 / 22.1<br>(182 / 21.3) |
| `mathri_cospi_p7_row` | [-π/2, π/2] | 33.4 / 5.0<br>(—) | 116 / 117<br>(—) | 116 / 117<br>(—) | 116 / 117<br>(—) |
| | All (log-uniform) | 22.0 / 19.1<br>(—) | 107 / 105<br>(—) | 107 / 106<br>(—) | 107 / 106<br>(—) |
| `mathri_cospi_p9` | [-π/2, π/2] | —<br>(38.8 / 6.0) | —<br>(121 / 121) | —<br>(121 / 121) | —<br>(121 / 121) |
| | All (log-uniform) | —<br>(26.0 / 19.1) | —<br>(111 / 112) | —<br>(112 / 112) | —<br>(111 / 112) |
| `mathri_cospi_p9_x2` | [-π/2, π/2] | —<br>(44.9 / 6.6) | —<br>(128 / 65.6) | —<br>(128 / 65.6) | —<br>(128 / 66.0) |
| | All (log-uniform) | —<br>(58.2 / 21.9) | —<br>(143 / 73.0) | —<br>(143 / 73.0) | —<br>(143 / 73.1) |
| `mathri_cospi_p9_x4` | [-π/2, π/2] | —<br>(73.9 / 6.5) | —<br>(166 / 39.2) | —<br>(167 / 39.3) | —<br>(167 / 39.3) |
| | All (log-uniform) | —<br>(122 / 24.0) | —<br>(217 / 51.1) | —<br>(217 / 51.1) | —<br>(217 / 51.1) |
| `mathri_cospi_p9_x8` | [-π/2, π/2] | —<br>(84.6 / 6.7) | —<br>(190 / 22.5) | —<br>(190 / 22.7) | —<br>(189 / 22.6) |
| | All (log-uniform) | —<br>(236 / 27.7) | —<br>(347 / 42.7) | —<br>(347 / 42.7) | —<br>(347 / 42.6) |
| `mathri_cospi_p25_row` | [-π/2, π/2] | 34.1 / 5.0<br>(—) | 116 / 116<br>(—) | 116 / 116<br>(—) | 116 / 116<br>(—) |
| | All (log-uniform) | 21.9 / 19.0<br>(—) | 109 / 107<br>(—) | 109 / 107<br>(—) | 109 / 107<br>(—) |
| `mathri_cospi_p26` | [-π/2, π/2] | 44.5 / 5.0<br>(34.2 / 6.0) | 126 / 126<br>(117 / 117) | 126 / 126<br>(117 / 117) | 126 / 126<br>(117 / 117) |
| | All (log-uniform) | 22.6 / 19.6<br>(25.8 / 19.1) | 108 / 106<br>(111 / 112) | 108 / 107<br>(111 / 112) | 108 / 106<br>(111 / 112) |
| `mathri_cospi_p26_x2` | [-π/2, π/2] | 36.1 / 2.8<br>(39.8 / 5.8) | 120 / 60.8<br>(123 / 62.6) | 119 / 60.5<br>(123 / 62.9) | 119 / 60.6<br>(123 / 62.6) |
| | All (log-uniform) | 40.0 / 14.4<br>(57.9 / 22.0) | 123 / 61.4<br>(142 / 72.8) | 123 / 61.4<br>(142 / 72.8) | 123 / 61.5<br>(143 / 72.8) |
| `mathri_cospi_p26_x4` | [-π/2, π/2] | 57.5 / 3.4<br>(69.2 / 5.7) | 148 / 33.6<br>(162 / 37.8) | 148 / 33.9<br>(162 / 37.7) | 148 / 33.7<br>(162 / 37.5) |
| | All (log-uniform) | 62.7 / 7.8<br>(122 / 23.9) | 152 / 34.9<br>(216 / 51.2) | 152 / 34.9<br>(217 / 51.2) | 152 / 34.9<br>(217 / 51.3) |
| `mathri_cospi_p26_x8` | [-π/2, π/2] | 59.7 / 3.7<br>(85.6 / 6.2) | 155 / 17.8<br>(177 / 21.0) | 155 / 18.0<br>(177 / 20.9) | 155 / 17.9<br>(177 / 21.0) |
| | All (log-uniform) | 84.4 / 6.8<br>(241 / 28.3) | 178 / 20.8<br>(345 / 42.5) | 178 / 21.0<br>(345 / 42.4) | 179 / 20.8<br>(345 / 42.5) |
| `mathri_cospi_p26_poly` | [-π/2, π/2] | —<br>(51.4 / 5.4) | —<br>(134 / 134) | —<br>(134 / 137) | —<br>(134 / 134) |
| | All (log-uniform) | —<br>(22.6 / 19.4) | —<br>(108 / 107) | —<br>(108 / 107) | —<br>(108 / 107) |
| `mathri_cospi_p26_poly_x2` | [-π/2, π/2] | —<br>(42.0 / 3.5) | —<br>(127 / 64.5) | —<br>(127 / 64.5) | —<br>(127 / 64.5) |
| | All (log-uniform) | —<br>(40.2 / 14.6) | —<br>(123 / 61.6) | —<br>(123 / 61.6) | —<br>(123 / 61.6) |
| `mathri_cospi_p26_poly_x4` | [-π/2, π/2] | —<br>(65.7 / 4.1) | —<br>(155 / 35.5) | —<br>(155 / 35.5) | —<br>(155 / 35.5) |
| | All (log-uniform) | —<br>(64.4 / 7.9) | —<br>(154 / 35.3) | —<br>(155 / 35.6) | —<br>(155 / 35.6) |
| `mathri_cospi_p26_poly_x8` | [-π/2, π/2] | —<br>(69.7 / 4.0) | —<br>(164 / 19.6) | —<br>(164 / 19.3) | —<br>(164 / 19.4) |
| | All (log-uniform) | —<br>(86.3 / 7.0) | —<br>(179 / 21.0) | —<br>(179 / 21.0) | —<br>(179 / 21.1) |
| `mathri_cospi_in` | [-π/2, π/2] | 48.9 / 13.7<br>(56.2 / 18.2) | 141 / 140<br>(144 / 145) | 140 / 140<br>(144 / 145) | 140 / 140<br>(144 / 145) |
| | All (log-uniform) | 45.2 / 35.3<br>(46.7 / 36.7) | 134 / 134<br>(135 / 136) | 134 / 134<br>(135 / 136) | 134 / 134<br>(135 / 135) |
| `mathri_cospi_in_x2` | [-π/2, π/2] | 66.2 / 14.8<br>(72.6 / 18.9) | 164 / 83.3<br>(169 / 85.3) | 164 / 83.2<br>(169 / 85.1) | 164 / 83.3<br>(168 / 85.2) |
| | All (log-uniform) | 89.0 / 38.5<br>(91.6 / 39.6) | 176 / 89.1<br>(178 / 90.2) | 176 / 89.0<br>(178 / 90.2) | 176 / 89.2<br>(178 / 90.2) |
| `mathri_cospi_in_x4` | [-π/2, π/2] | 105 / 14.8<br>(114 / 19.0) | 197 / 49.4<br>(211 / 52.7) | 197 / 49.2<br>(211 / 52.9) | 197 / 49.3<br>(211 / 52.7) |
| | All (log-uniform) | 187 / 41.3<br>(196 / 43.5) | 274 / 68.3<br>(280 / 69.9) | 274 / 68.2<br>(280 / 69.9) | 273 / 68.2<br>(280 / 70.0) |
| `mathri_cospi_in_x8` | [-π/2, π/2] | 145 / 14.9<br>(180 / 19.5) | 245 / 30.5<br>(279 / 34.7) | 245 / 30.5<br>(279 / 34.7) | 245 / 30.5<br>(278 / 34.8) |
| | All (log-uniform) | 382 / 46.4<br>(392 / 47.7) | 471 / 59.2<br>(481 / 60.4) | 471 / 59.2<br>(480 / 60.3) | 471 / 59.3<br>(479 / 60.4) |
| Apple `__tanpi` | [-π/2, π/2] | 55.3 / 19.4 | 55.3 / 19.4 | 55.3 / 19.4 | 55.3 / 19.3 |
| | All (log-uniform) | 48.0 / 17.7 | 48.0 / 17.8 | 48.0 / 17.8 | 48.0 / 17.9 |
| CORE-MATH `tanpi` | [-π/2, π/2] | 87.4 / 17.7 | 87.4 / 17.9 | 87.4 / 17.9 | 87.4 / 17.8 |
| | All (log-uniform) | 33.2 / 21.1 | 33.2 / 21.1 | 33.2 / 21.2 | 33.2 / 21.3 |
| `mathri_tanpi_cr` | [-π/2, π/2] | 50.6 / 14.6<br>(108 / 37.3) | 169 / 170<br>(219 / 220) | 170 / 171<br>(220 / 220) | 184 / 183<br>(234 / 234) |
| | All (log-uniform) | 39.3 / 24.7<br>(42.3 / 25.6) | 150 / 148<br>(151 / 151) | 149 / 149<br>(151 / 151) | 157 / 158<br>(161 / 162) |
| `mathri_tanpi_cr_x2` | [-π/2, π/2] | 62.4 / 13.0<br>(124 / 33.5) | 180 / 91.2<br>(235 / 119) | 180 / 93.4<br>(235 / 118) | 182 / 91.7<br>(237 / 119) |
| | All (log-uniform) | 72.3 / 27.3<br>(78.2 / 28.9) | 175 / 85.8<br>(177 / 88.6) | 175 / 85.8<br>(180 / 88.2) | 176 / 88.0<br>(183 / 91.0) |
| `mathri_tanpi_cr_x4` | [-π/2, π/2] | 94.3 / 12.9<br>(192 / 32.9) | 242 / 58.8<br>(316 / 77.0) | 243 / 58.5<br>(316 / 77.1) | 254 / 61.4<br>(327 / 79.8) |
| | All (log-uniform) | 144 / 29.5<br>(153 / 31.7) | 264 / 63.2<br>(270 / 64.6) | 265 / 63.3<br>(271 / 64.8) | 275 / 66.1<br>(282 / 68.0) |
| `mathri_tanpi_cr_x8` | [-π/2, π/2] | 120 / 12.6<br>(282 / 34.0) | 312 / 37.5<br>(429 / 52.8) | 310 / 37.8<br>(431 / 52.9) | 321 / 38.9<br>(450 / 54.6) |
| | All (log-uniform) | 271 / 32.1<br>(302 / 35.8) | 415 / 50.6<br>(441 / 54.3) | 414 / 50.9<br>(443 / 54.4) | 425 / 51.8<br>(456 / 55.7) |
| `mathri_tanpi_p0` | [-π/2, π/2] | 49.6 / 12.0<br>(99.3 / 25.1) | 132 / 132<br>(184 / 186) | 131 / 132<br>(183 / 186) | 132 / 132<br>(183 / 186) |
| | All (log-uniform) | 27.6 / 19.5<br>(30.4 / 19.9) | 111 / 111<br>(113 / 114) | 111 / 111<br>(113 / 114) | 111 / 111<br>(113 / 113) |
| `mathri_tanpi_p0_x2` | [-π/2, π/2] | 60.1 / 10.9<br>(90.8 / 19.2) | 148 / 74.2<br>(180 / 90.5) | 148 / 74.6<br>(180 / 92.0) | 148 / 74.6<br>(180 / 90.8) |
| | All (log-uniform) | 58.4 / 23.6<br>(61.5 / 24.1) | 144 / 73.6<br>(147 / 75.1) | 144 / 73.6<br>(147 / 75.2) | 144 / 73.6<br>(147 / 75.1) |
| `mathri_tanpi_p0_x4` | [-π/2, π/2] | 90.9 / 10.5<br>(137 / 18.6) | 182 / 42.0<br>(233 / 57.0) | 180 / 42.0<br>(232 / 57.0) | 181 / 42.1<br>(232 / 56.9) |
| | All (log-uniform) | 125 / 26.0<br>(131 / 26.8) | 220 / 51.7<br>(225 / 53.2) | 220 / 51.9<br>(225 / 53.2) | 220 / 51.8<br>(226 / 53.1) |
| `mathri_tanpi_p0_x8` | [-π/2, π/2] | 119 / 10.2<br>(187 / 18.2) | 220 / 26.6<br>(294 / 35.7) | 220 / 26.6<br>(295 / 35.9) | 220 / 26.6<br>(296 / 35.8) |
| | All (log-uniform) | 251 / 29.6<br>(272 / 32.3) | 354 / 43.7<br>(383 / 46.7) | 354 / 43.7<br>(382 / 46.7) | 355 / 43.7<br>(381 / 46.7) |
| `mathri_tanpi_p2` | [-π/2, π/2] | 39.0 / 5.8<br>(45.0 / 7.5) | 120 / 121<br>(126 / 128) | 120 / 121<br>(126 / 128) | 121 / 121<br>(126 / 128) |
| | All (log-uniform) | 25.5 / 18.9<br>(25.8 / 18.9) | 108 / 108<br>(109 / 108) | 108 / 108<br>(109 / 108) | 108 / 108<br>(109 / 108) |
| `mathri_tanpi_p2_x2` | [-π/2, π/2] | 39.1 / 4.2<br>(45.0 / 5.0) | 122 / 61.5<br>(128 / 65.0) | 122 / 61.5<br>(128 / 65.0) | 122 / 61.5<br>(128 / 65.0) |
| | All (log-uniform) | 42.4 / 14.6<br>(41.0 / 15.1) | 123 / 61.5<br>(124 / 62.1) | 123 / 61.6<br>(124 / 62.1) | 123 / 61.7<br>(124 / 62.1) |
| `mathri_tanpi_p2_x4` | [-π/2, π/2] | 60.9 / 4.7<br>(67.9 / 5.7) | 152 / 34.6<br>(159 / 36.3) | 152 / 34.6<br>(160 / 36.8) | 152 / 34.6<br>(159 / 36.4) |
| | All (log-uniform) | 64.2 / 8.6<br>(66.1 / 8.8) | 152 / 34.9<br>(154 / 35.5) | 152 / 34.9<br>(154 / 35.3) | 153 / 35.0<br>(154 / 35.5) |
| `mathri_tanpi_p2_x8` | [-π/2, π/2] | 65.4 / 5.1<br>(73.8 / 5.5) | 163 / 19.2<br>(172 / 20.3) | 164 / 19.3<br>(171 / 20.1) | 164 / 19.1<br>(171 / 20.3) |
| | All (log-uniform) | 89.0 / 8.3<br>(92.5 / 8.3) | 186 / 21.9<br>(189 / 22.4) | 186 / 21.8<br>(189 / 22.2) | 186 / 21.9<br>(189 / 22.3) |
| `mathri_tanpi_p19` | [-π/2, π/2] | 36.5 / 5.0<br>(40.8 / 5.5) | 117 / 117<br>(123 / 123) | 117 / 119<br>(123 / 123) | 117 / 117<br>(123 / 123) |
| | All (log-uniform) | 25.3 / 18.9<br>(25.6 / 18.9) | 107 / 107<br>(109 / 108) | 108 / 108<br>(109 / 108) | 108 / 107<br>(109 / 108) |
| `mathri_tanpi_p19_x2` | [-π/2, π/2] | 36.3 / 3.7<br>(40.7 / 4.2) | 118 / 60.0<br>(123 / 62.0) | 118 / 60.0<br>(123 / 62.1) | 118 / 59.6<br>(123 / 62.0) |
| | All (log-uniform) | 40.8 / 14.6<br>(42.4 / 14.5) | 124 / 61.9<br>(123 / 61.6) | 123 / 61.9<br>(123 / 61.4) | 124 / 61.9<br>(123 / 61.6) |
| `mathri_tanpi_p19_x4` | [-π/2, π/2] | 57.3 / 4.2<br>(62.2 / 4.6) | 150 / 34.1<br>(157 / 36.1) | 150 / 34.2<br>(157 / 36.3) | 150 / 34.0<br>(156 / 35.8) |
| | All (log-uniform) | 63.7 / 8.3<br>(64.6 / 8.4) | 151 / 34.7<br>(152 / 34.7) | 151 / 34.5<br>(152 / 34.6) | 152 / 34.6<br>(152 / 34.6) |
| `mathri_tanpi_p19_x8` | [-π/2, π/2] | 60.7 / 4.5<br>(66.3 / 4.7) | 157 / 18.4<br>(163 / 19.3) | 157 / 18.4<br>(164 / 19.5) | 158 / 18.8<br>(164 / 19.5) |
| | All (log-uniform) | 87.7 / 7.7<br>(89.4 / 8.0) | 183 / 21.8<br>(186 / 22.1) | 183 / 21.8<br>(186 / 22.1) | 182 / 21.8<br>(185 / 22.1) |
| `mathri_tanpi_in` | [-π/2, π/2] | 62.8 / 20.7<br>(112 / 38.1) | 155 / 153<br>(202 / 202) | 155 / 153<br>(202 / 204) | 155 / 153<br>(202 / 203) |
| | All (log-uniform) | 47.4 / 24.5<br>(50.2 / 25.8) | 130 / 133<br>(133 / 135) | 130 / 133<br>(133 / 136) | 130 / 133<br>(133 / 136) |
| `mathri_tanpi_in_x2` | [-π/2, π/2] | 77.9 / 20.3<br>(128 / 36.4) | 176 / 91.3<br>(231 / 116) | 176 / 91.5<br>(231 / 117) | 176 / 91.6<br>(231 / 117) |
| | All (log-uniform) | 81.3 / 26.9<br>(85.8 / 28.9) | 166 / 84.0<br>(172 / 86.9) | 166 / 84.1<br>(172 / 87.0) | 166 / 83.8<br>(173 / 86.8) |
| `mathri_tanpi_in_x4` | [-π/2, π/2] | 123 / 20.0<br>(198 / 36.0) | 219 / 55.3<br>(294 / 73.8) | 220 / 55.3<br>(294 / 73.9) | 220 / 55.2<br>(294 / 73.9) |
| | All (log-uniform) | 152 / 30.5<br>(161 / 33.0) | 243 / 60.5<br>(247 / 60.9) | 243 / 60.6<br>(247 / 61.0) | 242 / 60.3<br>(247 / 60.9) |
| `mathri_tanpi_in_x8` | [-π/2, π/2] | 175 / 19.6<br>(299 / 36.5) | 298 / 36.6<br>(411 / 51.9) | 298 / 36.6<br>(411 / 51.9) | 299 / 37.0<br>(413 / 52.0) |
| | All (log-uniform) | 295 / 35.1<br>(325 / 39.2) | 399 / 49.4<br>(419 / 52.5) | 399 / 49.5<br>(419 / 52.5) | 398 / 49.3<br>(419 / 52.6) |

## What is promised

Off the zeros and poles, `p0` is faithful, `pN` is within 2<sup>N</sup> ulps, and `cr` is correctly rounded to nearest-even. At the zeros and poles the result is the word IEEE 754-2019 (9.2.1) gives, as for the [binary32 functions](pif.md):

* `sinpi(n)` is a zero with the sign of `x`;
* `cospi(n + ½)` is `+0`;
* `tanpi(+n)` is `+0` for even `n` and `-0` for odd `n`, and `tanpi(-n) = -tanpi(n)`;
* `tanpi(n + ½)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Pi.SinPiSpec64`, `CosPiSpec64` and `TanPiSpec64` in [`Mathri/Pi/Spec.lean`](../Mathri/Pi/Spec.lean). `p0` and the `pN` use no axiom.

`cr` rests on the axioms in [`Mathri/Pi/F64/CR/TMD.lean`](../Mathri/Pi/F64/CR/TMD.lean): `sinpi_tmd`, `cospi_tmd` and `tanpi_tmd` say that `sin(πa)`, `cos(πa)` and `tan(πa)`, for `2^-60 ≤ a < 2^52`, are never within `2^-120` relative of a rounding boundary, and `pix_tmd` says the same of `πa` below `2^-60` with `2^-110`. `sinpi` and `cospi` use `sinpi_tmd`, `cospi_tmd` and `pix_tmd`, since they share the accurate path; `tanpi` uses `tanpi_tmd` and `pix_tmd`. They are taken from CORE-MATH's lists of hard-to-round inputs (`sinpi.wc`, `cospi.wc`, `tanpi.wc`) with about ten and four bits of margin; [`tools/tmd_pi64.c`](../tools/tmd_pi64.c) checks the lists against the bounds with MPFR.

## Programs

Every tier has a program of its own on `2^-60 ≤ |x| < 2^43`, with FMA:

| Tiers | `sinpi`, `cospi` | `tanpi` |
|---|---|---|
| `cr`, `p0`, `in` | [one kernel](#the-kernel-of-cr-p0-and-in) on a table row | [one kernel](#the-kernel-of-cr-p0-and-in) on two table entries |
| `pN`, scalar | [the same rows, short polynomials](#pn-on-the-rows-of-cr): `p2`, `p7`, `p25` | [no table](#pn): one quotient, `p2`, `p19` |
| `pN`, SPMD | [no table](#pn): one polynomial, `p2`, `p3`, `p26` | the same |

Elsewhere `pN` runs [a light program on its own kernel](#far-arguments). `cr`, `p0` and `in` call there, and where a test fails, cold, the older program described next. [Without FMA](#without-fma) `cr`, `p0` and `in` have the same kernel with split products.

That program runs on `a = |x|` and, for `sinpi` and `tanpi`, put the sign bit of `x` back at the end.

* At `a ≥ 2^52`, `x` is an integer. Below `2^53` its parity is the last bit of its word; above, it is even. `sinpi` and `tanpi` return the signed zero above, and `cospi` returns ±1.
* At `a < 2^-60`, `sinpi` and `tanpi` return `RN(x·RN(π))`, and `cospi` returns 1. The first is faithful down to the subnormals: `RN(π)` is within 2<sup>-54.5</sup> relative of π.
* Otherwise the reduction is exact: `a' = a - 2·round(a/2)` in [-1, 1], `y = 128·a'`, `K = round(y)`, `t = y - K`. So `t·π/128` is the reduced argument, and `|t| ≤ ½`.
* `rh + rl = t·(π/128)` as a double-double, with `π/128` as two doubles and one FMA for the error of `t·P1`. It is within 2<sup>-102</sup> relative (`Mathri.Pi.ppDD_spec`).
* At `t = 0` and `K ≡ 0 (mod 64)`, i.e. `2a` an integer, the result is a word of a four-entry table, indexed by `K mod 256 / 64`.
* Elsewhere the faithful kernel of [`mathri_sin_p0`](sin.md) runs at the table entry `K` (`sinpi`) or `K + 64` (`cospi`). `tanpi` divides the double-doubles of the fast kernel of `mathri_sin_cr` at the two entries, as [`mathri_tan_p0`](tan.md) does.

Without FMA, that program of `p0` and `cr` of the three functions and `in` of `sinpi` and `cospi` first takes a fast path on `2^-60 ≤ |x| < 2^43`, one unsigned comparison of the word (`Mathri/Pi/F64/Fast.lean`). It works on the signed `x`, with one shifter: `kf = x + 1.5·2^45` rounds `x` to a multiple `K/128`, `t = x - (kf - 1.5·2^45)` is exact and `|t| ≤ 1/256` (`ppRed45_spec`), and `K mod 256` is the low word of `kf`. Then `rh + rl = t·π` (`ppnDD128_spec`, bit for bit the double-double above on `128·t`), the exact cases come from the table, and the kernel runs at `K` or `K + 64` with no absolute value and no final sign. For `tanpi` (`Mathri/Pi/F64/FastTan.lean`) the `tan` kernel runs at `K`; at `x = n/2` the result is the zero of sign `sign(x) xor (n/2 mod 2)` for even `n`, and for odd `n` the infinity of sign `(K >> 7) & 1` with divide-by-zero, both from the low word of `kf`. The second stage of `cr` with FMA has the same fast path.

### The kernel of `cr`, `p0` and `in`

With FMA the three share the reduction above (`K` and the exact `t`, with no double-double of `t·π`), and one kernel, which gives `h + l`; `p0` returns `RN(h + l)`, and `cr` and `in` test it first.

`sinpi` and `cospi` (`Mathri/Pi/F64/RowKernel.lean`) take a row of four doubles, `S + S' ≈ sin a` and `P + P' ≈ π·cos a` at `a = Kπ/128` (`Mathri/Pi/F64/RowsData.lean`, written by [`tools/synth_pi_rows.py`](../tools/synth_pi_rows.py)). As the table holds `π·cos a`, the argument stays in half-turns, where it is one exact double:

    s = t·t
    c = fma(s, fma(s, C2, C1), C0)       (cos(πt) - 1)/t²
    d = fma(s, fma(s, D2, D1), D0)       (sin(πt)/(πt) - 1)/t²
    u = P·t;  u' = fma(P, t, -u)
    h = S + u;  h' = (S - h) + u
    l = fma(s, fma(u, d, S·c), (h' + S') + fma(P', t, u'))

`h + l` is within `168·2^-69` of the value, relatively.

`tanpi` (`Mathri/Pi/F64/TauKernel.lean`) takes `S + S' ≈ sin a` and `C + C' ≈ cos a` from the table of `sin`, and `τ = tan(πt)`:

    tan(a + πt) = (S + C·τ)/(C - S·τ)

with one polynomial and one division, whose quotient `q0` is corrected once by its remainder: `q0 + rr·inv` is within `47·2^-69`. The former kernel had two polynomials, of `sin` and `cos`.

* `p0` (`rowP0Fn_spec`, `tauP0Fn_spec`) rounds the pair once: 0.5 ulp and a little, off the subnormals.
* `cr` (`rowCRFn_spec`, `tauCRFn_spec`) returns it where `h + (l ± w·h)` agree, `w = 192/2^69` (`tanpi`: `68/2^69`). Elsewhere the second stage runs ([below](#cr)).
* `in` (`rowInFn_spec`, `tauInFn_spec`) returns `h` and the neighbour on the side of `l` where the value is clear of the binary64 numbers and of the midpoints between them by a margin (`Mathri.F64.NbrS`), `3/512` ulp for `sinpi` and `cospi` and `25/2^14` for `tanpi`. No axiom is needed there. Elsewhere the [interval program](#interval-versions) runs.

The certified functions are in [`Mathri/Pi/F64/RowInst.lean`](../Mathri/Pi/F64/RowInst.lean).

### `pN` on the rows of `cr`

In scalar code, `pN` of `sinpi` and `cospi` with FMA (`mathri_{sin,cos}pi_p2_row`, `_p7_row` and `_p25_row`, [`Mathri/Pi/F64/RowLow.lean`](../Mathri/Pi/F64/RowLow.lean)) takes the reduction, the row and the leading coefficients of the kernel above, and rounds once at the end without error-free sums:

    y = S + fma(s, fma(u, d, S·c), m)

| | `c`, `d` | `m` | Proved, in units of 2<sup>-53</sup> relative |
|---|---|---|---|
| `p2` | `C0`…`C2`, `D0`…`D2` | `fma(P, t, S')` | 3.91 |
| `p7` | `C0`, `C1`, `D0`, `D1` | `u` | 122 |
| `p25` | `C0`, `D0` | `u` | 2·10<sup>7</sup> |

In `p2` four roundings of the size of a unit are left: of `P` in the table, of `m`, of the sum with `s·(…)` and of the last sum. The first three are relative to `|πt|`, at most 1.02 times the result. The polynomials are at the end of the dependence chain in the table-free programs and off it here, where they multiply `s ≤ 2^-16`, so the latency is below that of `p0`, which a table-free `p2` does not reach on the M4 by the estimate of [`tools/m4est.py`](optimizing.md). The SPMD versions keep the table-free programs, as a row is a gather in each lane.

### `pN`

The table-free `pN` programs have no table and no branch but the range test and `t = 0`: one shifted sum rounds `x` to a multiple of 1 (`tanpi`: of ½), and one polynomial, or one quotient, covers the whole remainder.

    sinpi:  kf = x + C;  t = x - (kf - C)                       |t| ≤ ½,  ±sin(πt)
    cospi:  kf = x + C;  r = x - (kf - C);  t = ½ - |r|          ±sin(πt)
    tanpi:  kf = x + 1.5·2^51;  t = x - (kf - 1.5·2^51)          |t| ≤ ¼,  n/d or -d/n

`t` is exact in each, and the sign (for `tanpi` the parity of `K` too) is in the low bits of `kf`. The range is again `2^-60 ≤ |x| < 2^43`; [elsewhere](#far-arguments) the kernel runs behind another reduction. With `s = t²`:

| | Kernel | Bound |
|---|---|---|
| `mathri_sinpi_p2`, `mathri_cospi_p2` | `2t + t·(c0 + c1·s + … + c8·s^8)`, `c0 = RN(π - 2)` | 3.85·2<sup>-53</sup> |
| `mathri_sinpi_p3`, `mathri_cospi_p3` | `t·(c0 + … + c7·s^7)` | 7.88·2<sup>-53</sup> |
| `mathri_sinpi_p26`, `mathri_cospi_p26` | `t·(c0 + … + c4·s^4)` | 0.99·2<sup>-27</sup> |
| `mathri_tanpi_p2` | `n/d`, `n = 4t + t·(p0 + … + p3·s^3)`, `d` of degree 3 in `s` | 3.95·2<sup>-53</sup> |
| `mathri_tanpi_p19` | `n/d`, `n = t·(p0 + p1·s + p2·s²)`, `d` of degree 2 in `s` | 2<sup>-34</sup> |

Bounds are relative, `2^-53` relative being at most one ulp. In `p2` the exact `2t` (`4t`) carries most of the result, so that the last addition rounds nearly alone. The names in between run the next stronger program.

The shells take the kernel as a parameter with its promise (`Mathri.Pi.Mod1D.SinKer`, `CosKer`, `TanKer`, in `Mathri/Pi/F64/Mod1/`), and the kernels (`Mathri/Pi/F64/P2/Kernel.lean`, `TanKernel.lean` and the like) bound the polynomials piece by piece in `s` against the series of `sin(πt)/t` and `tan(πt)` with rational enclosures of the powers of π ([`Mathri/Real/PiSeries.lean`](../Mathri/Real/PiSeries.lean)).

On random and targeted inputs against MPFR the largest errors with FMA are 1.92, 3.91 and 4.79·10<sup>7</sup> ulps for `sinpi` and `cospi` (`p2` of `cospi` 2.11, `p3` 3.98), and 2.11 and 1.99·10<sup>5</sup> for `tanpi`.

### Far arguments

Outside `2^-60 ≤ |x| < 2^43` the `pN` programs call one of their own kernel (`Mathri.Pi.Mod1D.farFn`, [`Mathri/Pi/F64/Mod1/Far.lean`](../Mathri/Pi/F64/Mod1/Far.lean)). It has no table and no loop, and its choices are selects, so that the SPMD versions run it once for all lanes and not once for each lane out of the range:

* below `2^-60`, `x·RN(π)` (`cospi`: 1);
* below `2^53`, `x - 4m` for an integer `m`, exact, then the kernel;
* from `2^53` on, where `x` is an even integer, the zero with the sign of `x` (`cospi`: 1);
* for NaN and infinities, NaN.

### Kernel lower bounds

The kernels ask for `|sin(πa)|` and `|cos(πa)|` of at least 2<sup>-61</sup> when `2a` is not an integer. Near 0, `|sin(πa)| ≥ 2a ≥ 2^-59`. At `a ≥ ¼` a binary64 is a multiple of 2<sup>-54</sup>, so `a` is at least that far from the nearest multiple of ½, and both are at least 2<sup>-53</sup> (`Mathri.Pi.sin_pi_lower64`, `cos_pi_lower64`). The proofs are in `Mathri/Pi/F64*.lean`.

### `cr`

With FMA, `cr` has two stages. On `2^-60 ≤ |x| < 2^43`, off the exact points, the first runs [the kernel above](#the-kernel-of-cr-p0-and-in) and its rounding test. Where the test fails, and outside that range, the second stage is the program below, a work version named `mathri_sinpi_cr_dd` and so on.

The second stage shares the reduction, the table of exact points, the large inputs and the special values of `p0`. It differs in two places:

* Elsewhere on `[2^-60, 2^52)` the kernel is that of `mathri_sin_cr_dd` ([sin.md](sin.md)), with its Ziv test, at `K` or `K + 64`. If the test fails, the result is infinite and the accurate path (`c64_sinpi_accurate` or `c64_cospi_accurate`) runs on the word of `x`. That path is the integer reduction and the kernel of the accurate path of `mathri_sin_cr`, with `2^1258` in place of `⌊2^1258/π⌋`. The reduction is then exact: `128a = K + φ` with `φ` a multiple of `2^-224`. The kernel is within `2^-126` relative, under the `2^-120` of the axiom ([`Mathri/Pi/F64/CR/Acc.lean`](../Mathri/Pi/F64/CR/Acc.lean)).

  `tanpi` runs the kernel of `mathri_tan_cr_dd` ([tan.md](tan.md)) instead: the shared pair and one-division quotient at `K` and `K + 64`, with its Ziv test (`tan_cr_kernel`, width `3/2^69`). Its accurate path (`c64_tanpi_accurate`) is that of `mathri_tan_cr` on the exact reduction above: both integer kernels, each within `2^-126` of `sin(πa)` and `cos(πa)`, and their quotient by restoring division, rounded once. The result is within `2^-122` relative of `tan(πa)`, under the `2^-120` of `tanpi_tmd`, so unlike `tan` it needs no exception ([`Mathri/Pi/F64/CR/AccTan.lean`](../Mathri/Pi/F64/CR/AccTan.lean)). The test fails on about 0.007% of the inputs (0.002% for `sinpi`; [why](sin.md#the-test-of-the-second-stage)).
* Below `2^-60`, `cospi` returns 1, since `cos(πa)` is within `2^-116` of 1 and never reaches the midpoint `1 - 2^-54`. `sinpi` and `tanpi` compute `RN(πx)` in integers (`c64_pix_tiny`): `P = m·⌊π·2^126⌋` for the significand `m`, and the odd `2P + 1` scaled to the exponent of `x` is within `2^-126` relative of `πm` and never a tie. Shifting it with its round bit and sticky bit gives `RN(πx)`, subnormals included ([`Mathri/Pi/F64/CR/LinTiny*.lean`](../Mathri/Pi/F64/CR/LinTiny.lean)). `sin(πa)` and `tan(πa)` are within `2^-118` relative of `πa`, so `pix_tmd` makes `RN(sin(πa)) = RN(tan(πa)) = RN(πa)`.

The proofs are `Mathri.Pi.ppCRFn_spec` and `ppTanCRFn_spec` in [`Mathri/Pi/F64/CR/Spec.lean`](../Mathri/Pi/F64/CR/Spec.lean).

### Without FMA

`sinpi` and `cospi` of `cr`, `p0` and `in` run [the shell and the rows](#the-kernel-of-cr-p0-and-in) of the programs with FMA (`Mathri/Pi/F64/NoFma/RowKernel.lean`, `RowInst.lean`). `u = hi(P, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`, and `u' = hi(P, 27)·(t - hi(t, 26)) + (P - hi(P, 27))·t` is the rest of `P·t` within 2<sup>-73</sup>; then

    h = S + u;  h' = (S - h) + u
    l = s·((P·t)·d + S·c) + ((h' + S') + (P'·t + u'))

`h + l` is within `109·2^-69` of the value (`rowKerN_spec`). `cr` tests it with the ends `h + (l ∓ 2^-62·h)`: `2^-62·h` is exact, so that they are what an FMA gives (`ends_nf`).

`tanpi` of `cr` and `in` runs that kernel at `K` and `K + 64`, `sin` and `cos` with one evaluation of `c` and `d`, and [the quotient of `tan` without FMA](tan.md#without-fma) (`Mathri/Pi/F64/NoFma/TauRow.lean`, `tanKerN_spec`): within `219·2^-69`, with a test `2^-61` wide in `cr` and a margin of `7/2^10` ulp in `in`. `p0` of `tanpi` keeps the older program, whose kernel is less accurate and faster.

Where a test fails, outside the range, and for `tanpi_p0`, the older programs run. They have the shell of the older program with FMA, reduction, table of exact points, large inputs and path below 2<sup>-60</sup>, with two changes:

* The double-double is computed without FMA (`Mathri.Pi.ppnDD`, [`Mathri/Pi/F64/NoFma/Red.lean`](../Mathri/Pi/F64/NoFma/Red.lean)). `p = hi(P1, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`. `l = (hi(P1, 27)·(t - hi(t, 26)) + (P1 - hi(P1, 27))·t) + t·P2` carries the rest, and the Fast2Sum `rh = p + l`, `rl = (p - rh) + l` is exact. `rh + rl` is within 2<sup>-71</sup> relative of `t·π/128` (`ppnDD_spec`).
* The kernels are those of `sin` and `tan` without FMA ([sin.md](sin.md), [tan.md](tan.md)), which ask the reduction for 2<sup>-62</sup> (`sin` `p0`) and 2<sup>-69</sup> (`tan` `p0`, `sin` `cr`):
  * `p0` runs the faithful kernel of `sin` at `K` or `K + 64`, and for `tanpi` the quotient kernel of `tan` (`ppnSinFn_spec`, `ppnCosFn_spec`, `ppnTanFn_spec` in [`Mathri/Pi/F64/NoFma.lean`](../Mathri/Pi/F64/NoFma.lean)).
  * `pN` has its own programs, below.
  * `cr` of `sinpi` and `cospi` runs the two correctly rounded kernels of `sin` without FMA ([sin.md](sin.md#without-fma)), with their Ziv tests, and the same accurate path when both fail (`ppnCRFn_spec` in [`Mathri/Pi/F64/CR/NoFma.lean`](../Mathri/Pi/F64/CR/NoFma.lean)), under the same axioms.
  * `cr` of `tanpi` runs the quotient kernel of `tan` without FMA ([tan.md](tan.md#without-fma)), with its Ziv test, and the same accurate path when the test fails (`ppnTanCRFn_spec`).

The proofs take the double-double as a parameter with its promise (`PPDDOK dd ε δ`), and each kernel with its promise at that error (`PPKerOKe`, `SinCRKerOKe`, `TanKerOKe`), so the FMA programs and the FMA-free ones share them.

Their timings are in parentheses in the table of [Timings](#timings).

The largest errors measured for `p0` are those with FMA: 0.85 ulp, at the product `x·RN(π)` below 2<sup>-60</sup>.

#### `pN` without FMA

The [table-free programs](#pn) without FMA (`…NoFma` in `Mathri/Pi/F64/P*/Inst.lean`) are those with FMA, each `fma(a, b, c)` a product and a sum. Their roundings are small next to the last one, or next to the polynomial's distance, so the same bounds hold: the kernels are proved once, for `nf` true or false. The largest errors measured are 2.47, 4.16 and 4.79·10<sup>7</sup> ulps for `sinpi` and `cospi`, and 2.16 and 1.99·10<sup>5</sup> for `tanpi`.

On x86 without FMA, `cospi` keeps two programs on the table of `sin` in scalar code, 10–12% faster there than the table-free ones (`Registry.cospi.ladderNoFmaX86`): `mathri_cospi_p26` for `p26` and up, and `mathri_cospi_p9` for `p9` to `p25` ([`Mathri/Pi/F64/NoFma/Inst.lean`](../Mathri/Pi/F64/NoFma/Inst.lean)). They take the shell of `p0` without FMA with `rh = RN(t·P1)` and no `rl` (`Mathri.Pi.ppn1DD`, [`Mathri/Pi/F64/NoFma/Short.lean`](../Mathri/Pi/F64/NoFma/Short.lean)), within 1.35·2<sup>-53</sup> of `t·π/128`, and the kernels `d5nKer` and `d3nKer` of [`mathri_sin_p26` and `p9`](sin.md#without-fma), within 15·2<sup>-31</sup> and 227·2<sup>-52</sup>. The table-free `mathri_cospi_p26_poly` and `mathri_cospi_p3` run in the SPMD versions.

The errors of those two kernels, which the FMA-free `sin`, `cos` and `tan` use too, are dominated by the truncation, as with FMA; the looser reduction costs 2·2<sup>-52</sup> of the 227. Their third, `d2nKer` ([`Mathri/Sin/F64/P2/NoFma/Kernel.lean`](../Mathri/Sin/F64/P2/NoFma/Kernel.lean)), is the kernel of `mathri_sin_p2` with its two products split. The leading product `ch·rh` now rounds on its own, before `a5 = ch·rh + a4`: the tail is within 2<sup>-58</sup>·|sin a| + (2<sup>-52</sup> + 2<sup>-57</sup>)·|rh| of `sin(a + rh + rl)`, twice the `|rh|` term with FMA. `d1_rel` bounds `|rh|` by 2·|sin x|, which would give 4.3·2<sup>-53</sup> before the last rounding and 5.3 after. Near `kπ/128` the nearest multiple of π is at least 0.99·|r| away, where `sin` is at least 0.985·|r| (`sin_ge_sharp`), so `|rh| ≤ 1.02·|sin x|`: 2.33·2<sup>-53</sup> before the last rounding, 3.5·2<sup>-53</sup> after (`d2nKer_rel`), within 4 ulps.

## Interval versions

`mathri_sinpi_in`, `mathri_cospi_in` and `mathri_tanpi_in` (`Mathri/Pi/F64/IN/`, theorems `Mathri.Pi.F64.IN.Inst.sinpi_in`, `cospi_in`, `tanpi_in`) return a strict enclosure `[lo, hi]` of `f(x)` (`PiSpec64In`, `Mathri.F64.EnclX`), so that `lo` and `hi` are its directed roundings. At the zeros and poles both ends are the IEEE word of `cr` above. They first run [the kernel of `cr` and `p0`](#the-kernel-of-cr-p0-and-in), or [that without FMA](#without-fma), with a neighbour test (`Mathri.Pi.F64.RowInst.sinpi_in`, `Mathri.Pi.F64.NoFma.RowInst.sinpi_in` and so on). Where that fails runs the second stage of `cr`, or `cr` without FMA, with three changes:

* At the exact points of the table (`2a ∈ ℤ`, and for `tanpi` also `4a ∈ ℤ`, where `tan(πa) = ±1`) both ends are the table's value. `tanpi` tests `4a` (mask 31) with an 8-entry table instead of 4.
* Elsewhere on `[2^-60, 2^52)` the kernel is that of [`mathri_sin_in`](sin.md#interval-version) (`sin_in_kernel`) or [`mathri_tan_in`](tan.md) (`tan_in_kernel`): the double-double of `cr` and a test that needs no axiom, which gives `z = RZ(f(x))`. The ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`). If the test fails, the accurate path of `cr` runs truncating instead of rounding (`c64_sinpi_in_accurate`, `c64_cospi_in_accurate`, `c64_tanpi_in_accurate`): `RZ(f(x))` when no binary64 lies within 2<sup>-124</sup>·|f(x)| (`tanpi`: 2<sup>-122</sup>) of `f(x)`.
* Below `2^-60`, `cospi` gives `[1⁻, 1]` (`[1, 1]` at `±0`), and `sinpi` and `tanpi` compute `RZ(πx)` in integers (`c64_pix_in_tiny`, `Mathri/Pi/F64/IN/LinTiny.lean`): the same `2P + 1` as `cr`, shifted without its round bit.

The axioms are `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd` and `tanpi_in_tmd` (the accurate paths, `|f(x)|/2^124`, tan `/2^122`, off the exact points of each table) and `pix_in_tmd` (`|πx|/2^118` for `0 < x < 2^-60`), in [`Mathri/Pi/F64/IN/TMD.lean`](../Mathri/Pi/F64/IN/TMD.lean), with no exception. `tools/tmd_pi64.c in` re-checks CORE-MATH's lists against them. Without FMA (`…NoFma`), `sinpi_in` and `cospi_in` take the double-double of `cr` without FMA and the kernel of [`mathri_sin_in`](sin.md#without-fma) without FMA (`sin_in_nf_kernel`), whose test needs no axiom either (`Mathri.Pi.inNfFastFn_spec` in [`Mathri/Pi/F64/IN/NoFma.lean`](../Mathri/Pi/F64/IN/NoFma.lean)); `tanpi_in` the kernel of [`mathri_tan_in`](tan.md#without-fma) without FMA (`tan_in_nf_kernel`, `Mathri.Pi.inNfTanFn_spec`). The proofs are `Mathri.Pi.inFn_spec` and `inTanFn_spec` in [`Mathri/Pi/F64/IN/Spec.lean`](../Mathri/Pi/F64/IN/Spec.lean), on the rest of `tanpi_in` for any double-double and kernel (`inTanRestD_ok`). `tests/random_pi64.c` and `tests/hard_sin64.c` check them with `-DMATHRI_TEST_IN`.

## Tests

[`tests/random_pi64.c`](../tests/random_pi64.c) checks random and targeted inputs against MPFR's `sinpi`, `cospi` and `tanpi`. The targeted inputs are near multiples of `1/2^j`, tiny, huge, and exact multiples of 1/128. It checks the zeros and poles against the rules above, computed apart from MPFR. For `cr`, [`tests/hard_sin64.c`](../tests/hard_sin64.c) also runs CORE-MATH's hard-to-round inputs of `sinpi`, `cospi` and `tanpi` (both signs) against MPFR. `tools/check_c64.py` runs both, the latter with `SINPI_WC`, `COSPI_WC` and `TANPI_WC` naming `sinpi.wc`, `cospi.wc` and `tanpi.wc`.
