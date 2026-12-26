# `mathri_sinh_*`, `mathri_cosh_*`, `mathri_tanh_*`: binary64 hyperbolic functions

Each function has its public names: `mathri_<f>_p0` (faithful, no axiom) and `mathri_<f>_cr` (correctly rounded under `Mathri.TMD.<f>_tmd`), the ladders in [`Mathri/Registry.lean`](../Mathri/Registry.lean), and the interval version `mathri_<f>_in` ([Interval versions](#interval-versions)). The programs use FMA; without it each runs its own FMA-free program ([Without FMA](#without-fma)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `sinh` | [-π/2, π/2] | 57.9 / 14.8 | 57.9 / 14.7 | 57.9 / 14.6 | 57.9 / 14.7 |
| | All (log-uniform) | 25.0 / 18.9 | 25.0 / 18.9 | 25.0 / 18.9 | 25.0 / 18.9 |
| glibc `sinh` | [-π/2, π/2] | 117 / 34.3 | 117 / 34.4 | 116 / 34.3 | 117 / 34.4 |
| | All (log-uniform) | 29.2 / 25.1 | 34.9 / 30.9 | 34.6 / 30.9 | 25.1 / 21.2 |
| musl `sinh` | [-π/2, π/2] | 144 / 35.8 | 145 / 33.6 | 145 / 33.7 | 145 / 33.8 |
| | All (log-uniform) | 34.7 / 25.5 | 34.6 / 25.0 | 34.8 / 24.5 | 34.8 / 24.4 |
| CORE-MATH `sinh` | [-π/2, π/2] | 64.4 / 21.7 | 64.6 / 21.5 | 64.5 / 21.5 | 64.6 / 21.5 |
| | All (log-uniform) | 25.8 / 21.9 | 25.4 / 21.1 | 25.3 / 21.2 | 25.4 / 21.1 |
| `mathri_sinh_cr` | [-π/2, π/2] | 43.9 / 11.1<br>(68.3 / 19.4) | 173 / 174<br>(179 / 179) | 174 / 175<br>(179 / 180) | 187 / 187<br>(194 / 193) |
| | All (log-uniform) | 25.2 / 22.0<br>(24.6 / 19.7) | 153 / 151<br>(153 / 151) | 151 / 151<br>(152 / 151) | 161 / 161<br>(165 / 162) |
| `mathri_sinh_cr_x2` | [-π/2, π/2] | 61.6 / 12.6<br>(78.3 / 18.9) | 187 / 93.1<br>(193 / 98.8) | 187 / 93.2<br>(193 / 98.8) | 189 / 94.2<br>(194 / 99.6) |
| | All (log-uniform) | 55.5 / 23.3<br>(35.5 / 11.1) | 145 / 74.3<br>(146 / 74.9) | 145 / 74.5<br>(146 / 74.9) | 147 / 74.3<br>(147 / 74.2) |
| `mathri_sinh_cr_x4` | [-π/2, π/2] | 94.8 / 13.8<br>(123 / 19.8) | 247 / 60.4<br>(257 / 62.6) | 249 / 60.0<br>(258 / 62.5) | 259 / 62.6<br>(268 / 64.8) |
| | All (log-uniform) | 119 / 24.4<br>(64.0 / 7.5) | 190 / 44.1<br>(191 / 44.4) | 190 / 44.3<br>(192 / 44.6) | 201 / 47.3<br>(200 / 47.2) |
| `mathri_sinh_cr_x8` | [-π/2, π/2] | 130 / 14.0<br>(185 / 20.1) | 321 / 38.9<br>(342 / 41.5) | 321 / 39.3<br>(342 / 41.8) | 333 / 40.3<br>(358 / 42.6) |
| | All (log-uniform) | 214 / 25.6<br>(95.8 / 8.9) | 263 / 31.7<br>(265 / 32.1) | 263 / 31.8<br>(266 / 32.4) | 274 / 33.0<br>(280 / 33.1) |
| `mathri_sinh_p0` | [-π/2, π/2] | 56.6 / 8.4<br>(60.3 / 10.4) | 73.5 / 16.1<br>(139 / 140) | 73.2 / 16.1<br>(139 / 141) | 73.5 / 16.1<br>(139 / 140) |
| | All (log-uniform) | 25.0 / 20.7<br>(25.1 / 20.4) | 68.1 / 67.3<br>(110 / 110) | 68.3 / 67.4<br>(109 / 111) | 68.2 / 67.2<br>(109 / 111) |
| `mathri_sinh_p0_x2` | [-π/2, π/2] | 65.8 / 10.5<br>(69.4 / 11.8) | 88.5 / 16.0<br>(155 / 79.6) | 88.5 / 16.0<br>(155 / 79.2) | 88.5 / 16.0<br>(155 / 79.1) |
| | All (log-uniform) | 39.0 / 13.0<br>(38.7 / 12.5) | 115 / 56.3<br>(125 / 63.9) | 115 / 56.3<br>(125 / 64.0) | 115 / 55.3<br>(125 / 64.2) |
| `mathri_sinh_p0_x4` | [-π/2, π/2] | 96.6 / 10.9<br>(101 / 12.2) | 138 / 17.9<br>(193 / 47.2) | 138 / 17.9<br>(193 / 47.1) | 138 / 17.9<br>(193 / 47.1) |
| | All (log-uniform) | 72.2 / 9.9<br>(73.4 / 10.4) | 274 / 64.3<br>(166 / 38.3) | 273 / 64.2<br>(165 / 38.2) | 275 / 64.2<br>(166 / 38.1) |
| `mathri_sinh_p0_x8` | [-π/2, π/2] | 124 / 10.9<br>(134 / 12.3) | 196 / 19.1<br>(230 / 27.7) | 195 / 19.1<br>(230 / 27.6) | 194 / 19.1<br>(230 / 27.6) |
| | All (log-uniform) | 101 / 10.7<br>(105 / 11.1) | 562 / 68.4<br>(206 / 24.3) | 562 / 68.4<br>(206 / 24.3) | 561 / 68.5<br>(206 / 24.2) |
| `mathri_sinh_p2_x2` | [-π/2, π/2] | 76.8 / 17.7<br>(77.9 / 18.1) | 156 / 79.0<br>(159 / 82.2) | 156 / 79.1<br>(159 / 81.9) | 156 / 79.0<br>(158 / 82.1) |
| | All (log-uniform) | 54.6 / 21.1<br>(55.2 / 21.7) | 138 / 72.6<br>(138 / 73.8) | 138 / 73.4<br>(138 / 73.7) | 138 / 73.4<br>(138 / 73.9) |
| `mathri_sinh_p2_x4` | [-π/2, π/2] | 95.5 / 11.3<br>(98.8 / 12.8) | 186 / 44.6<br>(192 / 45.9) | 186 / 44.6<br>(192 / 45.8) | 186 / 44.8<br>(191 / 45.8) |
| | All (log-uniform) | 130 / 25.8<br>(131 / 25.5) | 223 / 52.5<br>(224 / 52.8) | 224 / 52.6<br>(224 / 52.9) | 224 / 52.6<br>(224 / 52.7) |
| `mathri_sinh_p2_x8` | [-π/2, π/2] | 111 / 9.1<br>(119 / 11.2) | 215 / 25.5<br>(238 / 28.6) | 216 / 25.2<br>(237 / 28.5) | 215 / 25.5<br>(237 / 28.6) |
| | All (log-uniform) | 265 / 30.8<br>(272 / 32.0) | 371 / 45.0<br>(377 / 45.6) | 372 / 45.1<br>(377 / 45.5) | 371 / 45.0<br>(377 / 45.5) |
| `mathri_sinh_p5` | [-π/2, π/2] | 43.5 / 6.3<br>(—) | 73.5 / 16.1<br>(—) | 73.5 / 16.1<br>(—) | 73.5 / 16.1<br>(—) |
| | All (log-uniform) | 24.5 / 20.1<br>(—) | 68.1 / 67.4<br>(—) | 68.4 / 67.4<br>(—) | 68.3 / 67.5<br>(—) |
| `mathri_sinh_p5_x2` | [-π/2, π/2] | 60.3 / 8.1<br>(—) | 88.8 / 16.0<br>(—) | 88.6 / 16.0<br>(—) | 88.6 / 15.9<br>(—) |
| | All (log-uniform) | 39.0 / 12.8<br>(—) | 114 / 55.2<br>(—) | 114 / 55.4<br>(—) | 115 / 56.2<br>(—) |
| `mathri_sinh_p5_x4` | [-π/2, π/2] | 87.6 / 8.3<br>(—) | 138 / 17.7<br>(—) | 138 / 17.7<br>(—) | 137 / 17.7<br>(—) |
| | All (log-uniform) | 71.6 / 9.7<br>(—) | 274 / 64.1<br>(—) | 274 / 64.0<br>(—) | 274 / 64.2<br>(—) |
| `mathri_sinh_p5_x8` | [-π/2, π/2] | 105 / 8.6<br>(—) | 194 / 19.1<br>(—) | 194 / 19.1<br>(—) | 195 / 19.1<br>(—) |
| | All (log-uniform) | 99.8 / 10.5<br>(—) | 561 / 68.6<br>(—) | 561 / 68.6<br>(—) | 562 / 68.7<br>(—) |
| `mathri_sinh_in` | [-π/2, π/2] | 66.1 / 18.4<br>(71.4 / 21.1) | 152 / 152<br>(158 / 158) | 152 / 152<br>(158 / 158) | 152 / 152<br>(158 / 158) |
| | All (log-uniform) | 40.7 / 22.5<br>(40.6 / 22.5) | 126 / 127<br>(127 / 127) | 126 / 127<br>(124 / 125) | 127 / 127<br>(127 / 127) |
| `mathri_sinh_in_x2` | [-π/2, π/2] | 83.1 / 20.9<br>(88.6 / 22.8) | 184 / 92.1<br>(189 / 95.8) | 184 / 91.8<br>(189 / 95.7) | 184 / 92.2<br>(189 / 95.8) |
| | All (log-uniform) | 57.4 / 20.0<br>(57.4 / 20.0) | 143 / 73.2<br>(143 / 73.3) | 143 / 73.3<br>(144 / 73.2) | 143 / 73.2<br>(143 / 73.1) |
| `mathri_sinh_in_x4` | [-π/2, π/2] | 127 / 21.7<br>(134 / 23.6) | 228 / 58.5<br>(236 / 60.6) | 228 / 58.5<br>(236 / 60.7) | 228 / 58.6<br>(236 / 60.7) |
| | All (log-uniform) | 82.9 / 13.4<br>(83.2 / 13.4) | 168 / 41.1<br>(169 / 41.4) | 169 / 41.3<br>(168 / 41.4) | 168 / 41.3<br>(169 / 41.4) |
| `mathri_sinh_in_x8` | [-π/2, π/2] | 189 / 21.4<br>(207 / 23.5) | 301 / 38.1<br>(315 / 39.4) | 301 / 38.0<br>(315 / 39.4) | 301 / 37.9<br>(316 / 39.3) |
| | All (log-uniform) | 131 / 14.8<br>(132 / 15.2) | 236 / 29.6<br>(239 / 29.9) | 236 / 29.6<br>(239 / 29.9) | 236 / 29.6<br>(239 / 29.8) |
| Apple `cosh` | [-π/2, π/2] | 57.8 / 14.5 | 57.8 / 14.5 | 57.8 / 14.4 | 57.9 / 14.5 |
| | All (log-uniform) | 25.9 / 18.9 | 25.9 / 18.9 | 26.0 / 18.9 | 25.9 / 18.9 |
| glibc `cosh` | [-π/2, π/2] | 67.5 / 15.8 | 67.6 / 15.8 | 67.5 / 15.7 | 67.5 / 15.8 |
| | All (log-uniform) | 28.6 / 24.8 | 24.7 / 21.2 | 28.4 / 24.9 | 24.5 / 21.2 |
| musl `cosh` | [-π/2, π/2] | 105 / 29.7 | 105 / 29.7 | 105 / 29.7 | 105 / 29.8 |
| | All (log-uniform) | 28.1 / 22.1 | 27.9 / 21.6 | 27.7 / 21.6 | 27.6 / 21.5 |
| CORE-MATH `cosh` | [-π/2, π/2] | 59.4 / 18.5 | 59.5 / 18.5 | 59.5 / 18.5 | 59.5 / 18.5 |
| | All (log-uniform) | 28.1 / 21.5 | 26.4 / 21.0 | 26.4 / 21.0 | 26.4 / 21.0 |
| `mathri_cosh_cr` | [-π/2, π/2] | 40.8 / 8.7<br>(52.2 / 13.5) | 161 / 160<br>(165 / 165) | 160 / 161<br>(166 / 167) | 161 / 161<br>(165 / 165) |
| | All (log-uniform) | 23.1 / 21.2<br>(20.9 / 18.5) | 146 / 140<br>(142 / 140) | 143 / 139<br>(143 / 140) | 144 / 140<br>(144 / 140) |
| `mathri_cosh_cr_x2` | [-π/2, π/2] | 54.7 / 9.3<br>(64.3 / 12.5) | 167 / 84.2<br>(174 / 87.2) | 166 / 84.2<br>(174 / 87.2) | 169 / 84.2<br>(176 / 88.5) |
| | All (log-uniform) | 54.5 / 22.7<br>(30.5 / 10.6) | 138 / 70.8<br>(138 / 70.5) | 138 / 70.8<br>(138 / 70.6) | 140 / 70.8<br>(140 / 70.8) |
| `mathri_cosh_cr_x4` | [-π/2, π/2] | 81.2 / 10.0<br>(94.1 / 13.2) | 222 / 54.6<br>(230 / 55.5) | 223 / 54.7<br>(231 / 56.1) | 233 / 57.6<br>(240 / 58.5) |
| | All (log-uniform) | 119 / 24.4<br>(60.9 / 7.1) | 177 / 40.7<br>(177 / 41.2) | 178 / 40.8<br>(178 / 41.3) | 187 / 43.7<br>(188 / 43.8) |
| `mathri_cosh_cr_x8` | [-π/2, π/2] | 98.6 / 9.5<br>(124 / 12.4) | 263 / 31.1<br>(269 / 32.3) | 261 / 31.3<br>(270 / 32.8) | 271 / 32.4<br>(283 / 34.3) |
| | All (log-uniform) | 219 / 25.9<br>(82.4 / 7.3) | 229 / 26.7<br>(225 / 26.7) | 227 / 27.0<br>(225 / 27.1) | 236 / 28.1<br>(238 / 28.7) |
| `mathri_cosh_p0` | [-π/2, π/2] | 46.2 / 7.0<br>(50.9 / 9.7) | 70.4 / 14.3<br>(136 / 136) | 70.4 / 14.3<br>(136 / 135) | 70.4 / 14.3<br>(136 / 136) |
| | All (log-uniform) | 33.3 / 18.8<br>(36.4 / 19.2) | 64.8 / 64.0<br>(127 / 129) | 64.8 / 64.0<br>(127 / 129) | 64.7 / 64.0<br>(127 / 129) |
| `mathri_cosh_p0_x2` | [-π/2, π/2] | 59.2 / 7.5<br>(63.4 / 9.0) | 79.0 / 13.4<br>(145 / 73.1) | 79.1 / 13.4<br>(145 / 73.2) | 79.2 / 13.4<br>(145 / 73.2) |
| | All (log-uniform) | 58.0 / 14.4<br>(61.5 / 15.2) | 108 / 51.7<br>(144 / 72.8) | 106 / 51.6<br>(144 / 72.7) | 106 / 51.8<br>(144 / 72.8) |
| `mathri_cosh_p0_x4` | [-π/2, π/2] | 85.2 / 7.8<br>(90.3 / 9.2) | 118 / 14.8<br>(181 / 44.1) | 118 / 14.8<br>(181 / 44.1) | 118 / 14.8<br>(181 / 44.3) |
| | All (log-uniform) | 88.3 / 10.6<br>(99.9 / 12.1) | 260 / 61.0<br>(193 / 46.4) | 261 / 60.9<br>(194 / 46.4) | 261 / 61.0<br>(194 / 46.5) |
| `mathri_cosh_p0_x8` | [-π/2, π/2] | 101 / 7.7<br>(112 / 8.7) | 153 / 15.4<br>(208 / 24.8) | 153 / 15.2<br>(208 / 24.8) | 153 / 15.3<br>(207 / 24.7) |
| | All (log-uniform) | 119 / 10.0<br>(128 / 11.3) | 536 / 65.8<br>(225 / 26.8) | 536 / 65.8<br>(225 / 26.9) | 536 / 65.8<br>(225 / 26.9) |
| `mathri_cosh_p2` | [-π/2, π/2] | 44.0 / 6.0<br>(48.5 / 7.9) | 126 / 126<br>(131 / 131) | 126 / 126<br>(131 / 131) | 126 / 126<br>(133 / 133) |
| | All (log-uniform) | 33.7 / 19.7<br>(36.8 / 20.2) | 123 / 124<br>(126 / 127) | 123 / 124<br>(127 / 128) | 124 / 124<br>(127 / 127) |
| `mathri_cosh_p2_x2` | [-π/2, π/2] | 48.1 / 5.4<br>(51.1 / 6.5) | 131 / 66.8<br>(132 / 67.6) | 131 / 67.0<br>(132 / 66.5) | 131 / 66.6<br>(133 / 67.1) |
| | All (log-uniform) | 58.7 / 17.3<br>(61.2 / 17.4) | 142 / 73.0<br>(145 / 74.0) | 142 / 72.9<br>(145 / 74.0) | 142 / 72.9<br>(145 / 74.1) |
| `mathri_cosh_p2_x4` | [-π/2, π/2] | 72.4 / 5.7<br>(75.4 / 6.5) | 162 / 38.7<br>(165 / 39.0) | 163 / 38.7<br>(165 / 39.0) | 162 / 38.7<br>(166 / 39.1) |
| | All (log-uniform) | 98.9 / 18.2<br>(102 / 18.7) | 191 / 44.9<br>(194 / 45.6) | 191 / 45.0<br>(194 / 45.5) | 191 / 45.0<br>(194 / 45.6) |
| `mathri_cosh_p2_x8` | [-π/2, π/2] | 80.2 / 5.5<br>(88.4 / 6.5) | 176 / 20.9<br>(182 / 21.7) | 176 / 20.9<br>(183 / 21.9) | 176 / 20.8<br>(183 / 21.8) |
| | All (log-uniform) | 189 / 22.3<br>(198 / 23.2) | 293 / 35.7<br>(302 / 36.7) | 293 / 35.7<br>(303 / 36.8) | 294 / 35.6<br>(303 / 36.9) |
| `mathri_cosh_p5` | [-π/2, π/2] | 49.1 / 5.0<br>(—) | 70.5 / 14.3<br>(—) | 70.4 / 14.3<br>(—) | 70.4 / 14.3<br>(—) |
| | All (log-uniform) | 34.8 / 19.4<br>(—) | 65.4 / 64.7<br>(—) | 65.3 / 64.8<br>(—) | 65.4 / 64.9<br>(—) |
| `mathri_cosh_in` | [-π/2, π/2] | 51.8 / 12.0<br>(55.5 / 14.4) | 140 / 138<br>(143 / 143) | 140 / 138<br>(143 / 143) | 140 / 138<br>(143 / 143) |
| | All (log-uniform) | 25.2 / 18.9<br>(25.1 / 18.9) | 116 / 116<br>(117 / 116) | 117 / 116<br>(117 / 116) | 117 / 116<br>(117 / 116) |
| `mathri_cosh_in_x2` | [-π/2, π/2] | 63.0 / 13.0<br>(68.6 / 15.0) | 164 / 82.9<br>(170 / 86.0) | 164 / 82.9<br>(171 / 85.9) | 164 / 82.5<br>(171 / 85.9) |
| | All (log-uniform) | 49.4 / 16.3<br>(49.2 / 16.4) | 136 / 69.5<br>(137 / 69.9) | 137 / 69.7<br>(136 / 69.4) | 136 / 69.9<br>(136 / 69.8) |
| `mathri_cosh_in_x4` | [-π/2, π/2] | 94.1 / 13.6<br>(101 / 15.4) | 200 / 51.2<br>(207 / 52.6) | 199 / 51.8<br>(207 / 52.7) | 199 / 51.7<br>(207 / 52.6) |
| | All (log-uniform) | 72.6 / 10.4<br>(73.6 / 10.6) | 156 / 37.9<br>(156 / 37.9) | 156 / 38.0<br>(156 / 38.0) | 156 / 38.1<br>(156 / 38.0) |
| `mathri_cosh_in_x8` | [-π/2, π/2] | 124 / 13.2<br>(139 / 15.1) | 239 / 29.8<br>(249 / 31.4) | 239 / 29.9<br>(249 / 31.3) | 239 / 29.8<br>(249 / 31.2) |
| | All (log-uniform) | 107 / 11.6<br>(108 / 11.8) | 203 / 25.3<br>(206 / 25.9) | 202 / 25.3<br>(206 / 25.9) | 202 / 25.3<br>(206 / 25.9) |
| Apple `tanh` | [-π/2, π/2] | 55.8 / 12.6 | 55.8 / 12.6 | 55.8 / 12.6 | 55.9 / 12.6 |
| | All (log-uniform) | 25.9 / 18.9 | 25.9 / 18.9 | 25.9 / 18.9 | 26.0 / 18.9 |
| glibc `tanh` | [-π/2, π/2] | 140 / 35.5 | 140 / 35.8 | 140 / 35.6 | 139 / 35.6 |
| | All (log-uniform) | 27.9 / 18.7 | 27.9 / 18.7 | 27.9 / 18.6 | 27.9 / 18.6 |
| musl `tanh` | [-π/2, π/2] | 150 / 33.2 | 151 / 32.7 | 151 / 32.8 | 151 / 32.7 |
| | All (log-uniform) | 43.2 / 22.9 | 43.2 / 22.2 | 43.2 / 22.2 | 43.3 / 22.3 |
| CORE-MATH `tanh` | [-π/2, π/2] | 97.7 / 22.5 | 97.7 / 22.6 | 97.7 / 22.6 | 97.7 / 22.6 |
| | All (log-uniform) | 24.7 / 19.3 | 24.7 / 19.2 | 24.7 / 19.3 | 24.7 / 19.4 |
| `mathri_tanh_cr` | [-π/2, π/2] | 60.5 / 11.8<br>(66.9 / 17.5) | 176 / 176<br>(185 / 185) | 177 / 177<br>(186 / 186) | 190 / 190<br>(200 / 200) |
| | All (log-uniform) | 25.6 / 21.9<br>(24.1 / 17.7) | 131 / 130<br>(132 / 130) | 131 / 130<br>(132 / 130) | 140 / 139<br>(144 / 140) |
| `mathri_tanh_cr_x2` | [-π/2, π/2] | 67.1 / 12.5<br>(76.8 / 17.0) | 193 / 97.4<br>(205 / 103) | 192 / 97.4<br>(205 / 103) | 194 / 97.8<br>(208 / 104) |
| | All (log-uniform) | 54.5 / 22.7<br>(38.0 / 14.2) | 139 / 71.2<br>(140 / 71.8) | 139 / 71.4<br>(140 / 71.7) | 140 / 71.0<br>(141 / 71.2) |
| `mathri_tanh_cr_x4` | [-π/2, π/2] | 97.8 / 13.9<br>(119 / 19.5) | 245 / 59.8<br>(271 / 65.8) | 245 / 59.8<br>(273 / 66.1) | 258 / 62.7<br>(280 / 68.4) |
| | All (log-uniform) | 118 / 23.9<br>(55.7 / 6.7) | 177 / 41.0<br>(176 / 41.4) | 178 / 41.1<br>(176 / 41.6) | 189 / 44.0<br>(185 / 43.7) |
| `mathri_tanh_cr_x8` | [-π/2, π/2] | 131 / 13.8<br>(171 / 19.0) | 317 / 38.6<br>(347 / 42.2) | 319 / 38.7<br>(348 / 42.4) | 330 / 39.6<br>(358 / 43.8) |
| | All (log-uniform) | 212 / 25.1<br>(73.3 / 6.2) | 226 / 27.0<br>(229 / 27.7) | 226 / 27.2<br>(230 / 27.7) | 239 / 28.0<br>(245 / 29.2) |
| `mathri_tanh_p0` | [-π/2, π/2] | 57.8 / 8.0<br>(62.7 / 9.8) | 90.3 / 16.2<br>(143 / 144) | 90.2 / 16.2<br>(143 / 143) | 90.3 / 16.4<br>(143 / 143) |
| | All (log-uniform) | 20.5 / 17.6<br>(20.7 / 17.5) | 64.9 / 64.4<br>(105 / 106) | 64.9 / 64.2<br>(106 / 106) | 64.9 / 64.4<br>(105 / 107) |
| `mathri_tanh_p0_x2` | [-π/2, π/2] | 69.4 / 10.2<br>(73.2 / 11.2) | 109 / 13.8<br>(155 / 77.0) | 109 / 13.8<br>(155 / 77.3) | 109 / 13.8<br>(155 / 78.1) |
| | All (log-uniform) | 25.9 / 9.6<br>(26.7 / 9.7) | 106 / 51.8<br>(113 / 56.5) | 106 / 51.8<br>(112 / 56.6) | 107 / 52.4<br>(112 / 56.7) |
| `mathri_tanh_p0_x4` | [-π/2, π/2] | 97.7 / 11.1<br>(102 / 11.9) | 148 / 15.5<br>(196 / 47.1) | 148 / 15.4<br>(196 / 47.2) | 148 / 15.4<br>(196 / 47.2) |
| | All (log-uniform) | 47.9 / 5.5<br>(48.2 / 5.6) | 264 / 61.4<br>(146 / 33.1) | 264 / 61.4<br>(146 / 33.1) | 263 / 61.3<br>(146 / 33.1) |
| `mathri_tanh_p0_x8` | [-π/2, π/2] | 120 / 10.8<br>(133 / 12.1) | 186 / 15.5<br>(235 / 28.6) | 185 / 15.3<br>(235 / 28.7) | 186 / 15.5<br>(235 / 28.6) |
| | All (log-uniform) | 66.6 / 5.5<br>(71.0 / 6.0) | 540 / 65.8<br>(174 / 20.6) | 540 / 65.7<br>(174 / 20.6) | 539 / 65.8<br>(174 / 20.7) |
| `mathri_tanh_p2_x2` | [-π/2, π/2] | 78.4 / 16.6<br>(84.7 / 17.3) | 109 / 13.8<br>(165 / 84.6) | 109 / 13.8<br>(165 / 84.7) | 109 / 13.8<br>(165 / 84.3) |
| | All (log-uniform) | 55.0 / 19.7<br>(55.4 / 19.8) | 117 / 57.1<br>(139 / 73.4) | 116 / 56.7<br>(139 / 73.3) | 117 / 56.9<br>(139 / 72.6) |
| `mathri_tanh_p2_x4` | [-π/2, π/2] | 94.9 / 10.0<br>(104 / 11.6) | 148 / 15.2<br>(194 / 46.3) | 148 / 15.2<br>(194 / 46.3) | 148 / 15.2<br>(194 / 46.4) |
| | All (log-uniform) | 132 / 24.9<br>(132 / 25.1) | 276 / 64.6<br>(223 / 53.2) | 276 / 64.6<br>(224 / 53.2) | 275 / 64.7<br>(223 / 53.2) |
| `mathri_tanh_p2_x8` | [-π/2, π/2] | 103 / 8.3<br>(119 / 10.1) | 185 / 15.4<br>(217 / 26.2) | 186 / 15.4<br>(218 / 26.1) | 185 / 15.4<br>(218 / 26.1) |
| | All (log-uniform) | 270 / 31.2<br>(270 / 32.3) | 563 / 69.0<br>(365 / 44.8) | 563 / 69.1<br>(365 / 44.7) | 566 / 69.4<br>(365 / 44.7) |
| `mathri_tanh_p2_tab` | [-π/2, π/2] | 47.9 / 6.2<br>(—) | 90.7 / 16.3<br>(—) | 90.6 / 16.3<br>(—) | 90.7 / 16.3<br>(—) |
| | All (log-uniform) | 20.9 / 17.8<br>(—) | 65.0 / 64.5<br>(—) | 65.0 / 64.5<br>(—) | 64.9 / 64.3<br>(—) |
| `mathri_tanh_p2_tab_x2` | [-π/2, π/2] | 60.9 / 7.7<br>(—) | 109 / 13.8<br>(—) | 109 / 13.8<br>(—) | 109 / 13.8<br>(—) |
| | All (log-uniform) | 26.4 / 9.8<br>(—) | 110 / 52.6<br>(—) | 109 / 52.0<br>(—) | 109 / 51.8<br>(—) |
| `mathri_tanh_p2_tab_x4` | [-π/2, π/2] | 86.3 / 8.2<br>(—) | 148 / 15.2<br>(—) | 148 / 15.2<br>(—) | 148 / 15.2<br>(—) |
| | All (log-uniform) | 47.9 / 5.5<br>(—) | 264 / 61.2<br>(—) | 263 / 61.3<br>(—) | 263 / 61.1<br>(—) |
| `mathri_tanh_p2_tab_x8` | [-π/2, π/2] | 106 / 8.5<br>(—) | 186 / 15.3<br>(—) | 186 / 15.3<br>(—) | 185 / 15.4<br>(—) |
| | All (log-uniform) | 66.9 / 5.4<br>(—) | 541 / 65.7<br>(—) | 540 / 65.7<br>(—) | 541 / 65.8<br>(—) |
| `mathri_tanh_in` | [-π/2, π/2] | 72.6 / 16.2<br>(81.2 / 20.3) | 162 / 161<br>(171 / 171) | 162 / 161<br>(171 / 171) | 162 / 161<br>(171 / 171) |
| | All (log-uniform) | 32.1 / 19.1<br>(32.4 / 19.2) | 116 / 117<br>(116 / 117) | 116 / 117<br>(116 / 117) | 116 / 117<br>(116 / 117) |
| `mathri_tanh_in_x2` | [-π/2, π/2] | 87.7 / 18.4<br>(100 / 22.3) | 186 / 94.0<br>(202 / 100) | 186 / 93.9<br>(202 / 100) | 186 / 93.9<br>(202 / 100) |
| | All (log-uniform) | 49.2 / 17.2<br>(49.3 / 17.5) | 140 / 69.9<br>(139 / 70.5) | 137 / 69.9<br>(138 / 70.8) | 137 / 69.8<br>(138 / 70.2) |
| `mathri_tanh_in_x4` | [-π/2, π/2] | 124 / 19.4<br>(144 / 23.8) | 224 / 56.0<br>(246 / 62.6) | 223 / 56.1<br>(246 / 62.6) | 224 / 56.2<br>(246 / 62.7) |
| | All (log-uniform) | 73.2 / 10.5<br>(73.3 / 10.6) | 155 / 37.9<br>(155 / 37.9) | 154 / 37.8<br>(155 / 37.9) | 154 / 37.8<br>(155 / 37.9) |
| `mathri_tanh_in_x8` | [-π/2, π/2] | 178 / 19.4<br>(215 / 24.5) | 299 / 37.3<br>(324 / 40.4) | 299 / 37.3<br>(324 / 40.4) | 299 / 37.3<br>(323 / 40.5) |
| | All (log-uniform) | 110 / 11.1<br>(119 / 11.6) | 205 / 25.4<br>(212 / 26.2) | 204 / 25.4<br>(210 / 26.2) | 204 / 25.4<br>(211 / 26.2) |

## Programs

The three functions work on `a = |x|` from its word `ax = bits(x) & 0x7fff…`, with the sign of `x` put back at the end for `sinh` and `tanh` (`Mathri.Atan.a64Sgn`), and run the kernel of the binary64 `exp` (`efKer64F` with FMA, `efnKer64` without, [exp.md](exp.md)): `(th, fl, sb)` with `th + fl` within `44·2^-69` of `2^(x/log 2 - ie)`, relatively, and `ie` in the word `sb`. Its output scaled by `q = 2^(ie - 1)` costs nothing: `q` is the word of 0.5 plus `ie·2^52`, and `th·q` is exact. The promises are `SinhSpec64`, `CoshSpec64` and `TanhSpec64` of [`Mathri/Sinh/Spec.lean`](../Mathri/Sinh/Spec.lean), with `p = 0`.

### `cosh`

`Mathri/Sinh/F64/Fn.lean`, `Kernel.lean` and `Spec.lean`:

    a < 26:   kernels on a and -a, (th⁺, fl⁺, sb⁺) and (th⁻, fl⁻, sb⁻)
              P = th⁺·q⁺,  N = th⁻·q⁻                         exact (|ie±| ≤ 38)
              s = P + N,  e = P + N - s                        Fast2Sum, the larger of P and N first
              y = s + (e + (fl⁺·q⁺ + fl⁻·q⁻))                 ≈ (e^a + e^-a)/2
    a ≥ 26:   kernel on h = a·0.5 (exact):  (th, fl, sb)
              hi = th·th,  lo = fma(th, th, -hi)               exact
              z  = hi + (lo + fl·((th + th) + fl))             ≈ (th + fl)² ≈ 2^(a/log 2 - 2·ie)
              y  = z·2^(2·ie - 1)                              by adding (2·ie - 1)·2^52 to the word of z

The big path drops `e^-a`, at most `2^-74·e^a`, and squares `e^(a/2)`, since `e^a` itself may lie past the kernel's range (`a < 1024·log 2`). The middle path rounds to within `c·2^-59` of `c = (e^a + e^-a)/2` before its last addition, which is then faithful (`chMid_spec`, with `chMid_real`; the Fast2Sum is exact by `chErr_spec`); on the big path `hi + t` is within `2^-58` of `T²`, `T = 2^(a/(2·log 2) - ie)` (`chBig_spec`, `chSq_real`), and `T² = 2^(X - 2·ie)` is `c/2^(2·ie - 1)` up to `2^-74` relatively, so the rounding is within an ulp, and the word adds `2·ie - 1` to the exponent exactly (`scale_word`) below `2^1024` (`chFinal`).

The ends of the range are on the words: `ax ≥ 0x408633ce8fb9f87e` (`≥ 1025·log 2`, where `cosh x ≥ 2^1024`) gives `+∞`, and so does `±∞`; the kernel of `exp` takes `x < 1024·log 2`, and `cosh` is finite up to `0x408633ce8fb9f87d`, about `1025·log 2`, which is why the big path squares `e^(a/2)` (`a/2` is exact, and there `a/log 2 ≤ 1025 - 2^-44`). NaN gives NaN. `coshF64_spec` and `coshFn64_spec` in `Spec.lean`; the program is `Mathri.Sinh.F64.Inst.cosh_p0`. The largest error measured by the random tests is 0.5003 ulp.

### `sinh`

`Mathri/Sinh/F64/SinhFn.lean`, `SinhPoly.lean`, `SinhKernel.lean` and `SinhSpec.lean`:

    a < 2^-26:   x                                   (±0 and subnormals included)
    a < 1/8:     y = a + a·a²·(S3 + a²·(S5 + a²·(S7 + a²·S9)))
    a < 26:      kernels on a and -a as for cosh, P > N
                 s = P - N,  e = (P - s) - N                    Fast2Sum
                 y = s + (e + (fl⁺·q⁺ - fl⁻·q⁻))                ≈ (e^a - e^-a)/2
    a ≥ 26:      cosh's big path (below 0x408633ce8fb9f87e)

`S3 … S9` are the binary64 values nearest to `1/6`, `1/120`, `1/5040` and `1/362880`, with no FMA in the polynomial; `shPoly64_spec` checks them against rational bounds. Before its last rounding, `a + n` is within `2^-54·sinh a` of `sinh a` (`sh_outer64`): the truncation after `a^9` is below `2^-55·a`, and the roundings of `n ≈ a³/6` cost `u·a³ ≤ 2^-59·a`. The Horner part is that of the binary32 `sinh` ([sinhf.md](sinhf.md), `sh_horner`). Below `2^-26`, `x` is within `2^-54` of `sinh x` relatively (`sinh_tiny`). On the middle path `P > N`, so the Fast2Sum of the difference is exact (`shErr_spec`); `e^2a ≥ 5/4` from `a = 1/8` up, so `A + B ≤ 9·(A - B)` for `A = e^a/2` and `B = e^-a/2`, and the rest is within `(A + B)·2^-59` of `A - B` before the last addition (`shMid_real`, `shMid_spec`). On the big path `e^-a/2` is below `2^-74·sinh a`, so `cosh`'s path serves, with `c/2^(2·ie - 1)` now within `2^-74` below `T²` instead of above (`shFinal`, `shBig_spec`).

`ax ≥ 0x408633ce8fb9f87e` gives `±∞` (there `a/log 2 ≥ 1025 + 2^-46`, so `sinh a ≥ 2^1024`: `sinh_ge_of_word`), and so does `±∞`; NaN gives NaN, `±0` give `±0`. `sinhF64_spec` and `sinhFn64_spec` in `SinhSpec.lean`; the program is `Mathri.Sinh.F64.Inst.sinh_p0`. The largest error measured is 0.6968 ulp.

### `tanh`

`Mathri/Sinh/F64/P0/TanhFn.lean`, `TanhPoly.lean`, `TanhDiv.lean` and `TanhSpec.lean`, on the shell, the exp path and the real facts of `Mathri/Sinh/F64/TanhFn.lean`, `TanhKernel.lean` and `TanhSpec.lean`:

    a < 2^-27:   x
    a < 1/8:     z = a·a,  az = a·z,  z2 = z·z
                 h = fma(z2·z2, fma(z2, C15, fma(z, C13, C11)), fma(z2, fma(z, C9, C7), fma(z, C5, C3)))
                 y = fma(az, h, a)
    a < 19.06…:  the exp path below                       (word 0x40330fc1931f09ca)
    otherwise:   ±1                                       (±∞ included)

`C3 … C15` are the binary64 Taylor coefficients of `tanh` (`-1/3, 2/15, -17/315, …`, rounded). On the polynomial path Estrin's scheme puts `h` within `2^-52` of `P(s)`, `s = a²` (`th_estrin` in `P0/TanhPoly.lean`, each step's error listed in the file's header), and `az·h` within `a·s·2^-50` of `a·s·P(s)` (`th_azh`), so `a + az·h` is within `a·2^-56` of `a·(1 + s·P(s))`, itself within `a·2^-58` of `tanh a` (`tanh_poly` in `Mathri/Real/Tanh.lean`, from Taylor's polynomials of `e^±a` to degree 13), and the last FMA rounds faithfully (`thPolyE_spec`). Below `2^-27`, `x` is within `|x|³/2` of `tanh x` (`tanh_tiny`), so within `2^-53` relatively.

The exp path runs the kernel at `-2a = -(a + a)` (exact): `(th, fl, sb)`, `th + fl ≈ 2^(-2a/log 2 - ie)`, and `tanh a = (1/2 - A)/(1/2 + A)` with `A = e^(-2a)/2` (`tanh_exp`):

    q  = 2^(ie - 1) from the word;  P = th·q  (exact),  F = fl·q
    Ph = P + F,  Pl = F - (Ph - P)                          Fast2Sum, exact
    nh = 0.5 - Ph,  nl = ((0.5 - nh) - Ph) - Pl             (0.5 - nh) - Ph exact
    dh = 0.5 + Ph,  dl = (Ph - (dh - 0.5)) + Pl             Ph - (dh - 0.5) exact
    inv = 1/dh,  q0 = nh·inv
    y  = fma(fma(-q0, dh, nh) + fma(-q0, dl, nl), inv, q0)  ≈ (nh + nl)/(dh + dl)

`Ph + Pl` is within `60·2^-69·A + 2^-200` of `A` (`th_V`), so `nh + nl` and `dh + dl` are within `2^-64` of `1/2 - A` and `1/2 + A` and their quotient within `2^-61` of `tanh a` (`th_ratio`). The quotient takes one division: with `D = dh + dl`, `Q = (nh + nl)/D` and `|inv·D - 1| ≤ e`, the sum `s` of the two FMA remainders is `D·(Q - q0)` up to its rounding, and `s·inv + q0 - Q = (s - R)·inv + (Q - q0)·(inv·D - 1)`, so the result before the last rounding is within `|Q|·e·(e + 2^-52) + 2^-71` of `Q` (`thDiv1_real` in `P0/TanhDiv.lean`). `inv = RN(1/dh)` gives `e = 2^-49`, and the last FMA rounds faithfully (`thDiv1F_good`): `tanh a ≥ 1/9` there, so half an ulp is at least `2^-57.2`. From `a = 19` up, `tanh a` is within `2^-53` below 1 (`tanh_big`), so `1` is within an ulp. `0x40330fc1931f09ca` is the least word with `RN(tanh a) = 1`. `±∞` give `±1`, NaN gives NaN, `±0` give `±0`. `tanhP0Fn64_spec` in `P0/TanhSpec.lean`; the program is `Mathri.Sinh.F64.P0.GenTanh.tanh_p0`. The largest error measured is 0.5254 ulp.

### The first stages of `cr`

`mathri_sinh_cr`, `mathri_cosh_cr` and `mathri_tanh_cr` with FMA have three stages. The first is a short kernel in plain binary64 with a rounding test. Where the test fails, the program calls the [second](#the-second-stages-of-cr) out of line. Where that one's test fails too, and outside the first stage's range, the third runs: the whole programs `mathri_sinh_cr_dd`, `mathri_cosh_cr_dd` and `mathri_tanh_cr_dd` (work versions), which the later sections describe as `cr`. Only the third needs an axiom.

| | Range of the first stage | Not decided by it, on `\|x\| ≤ π/2` |
|---|---|---|
| `sinh` | `1/16 ≤ \|x\| < 3.4` | 5.8%: 4% below `1/16`, 1.8% by the test |
| `cosh` | `2^-26 ≤ \|x\| < 3.4` | 0.7% |
| `tanh` | `1/16 ≤ \|x\| < 4` | 4.8%: 4% below `1/16`, 0.8% by the test |

**`sinh` and `cosh`** ([`HypQuickFn.lean`](../Mathri/Sinh/F64/CR/HypQuickFn.lean), `quickSinhFn`, `quickCoshFn`) take `e^x/2` and `e^-x/2` from one reduction of the signed `x`:

    k, r                                               exp's reduction by log 2/512 (exp.md), with a biased shifter
    tp, lp;  tm, lm                                    2^(±k/512)/2 = t·(1 + l), t with 42 bits (expm1's table)
    e = fma(r², C4, 1/2);  o = C3·r                    the even and the odd part
    qp = fma(r², e + o, r + fma(lp, r, lp))            e^r - 1, with lp
    qm = fma(r², e - o, fma(-lm, r, lm) - r)           e^-r - 1, with lm
    h = tp ∓ tm                                        exact
    l = fma(tp, qp, ∓(tm·qm));  g = (tp + tm)·0x1.64p-61
    h + l, if h + (l - g) = h + (l + g)

The bias of the shifter halves both exponentials, and the word of `e^-x` comes from that of `e^x` by one subtraction. The error is at most `4.86·2^-63·(tp + tm)`, `3.66·2^-63` in the largest case found, and the width `g` is `5.56·2^-63` (`HypQuick.lean`).

**`tanh`** ([`TanhQuickFn.lean`](../Mathri/Sinh/F64/CR/TanhQuickFn.lean), `tqFn`) takes 32 intervals to an octave, a row `T + Tl = tanh c`, `A + Al = 1 - tanh² c` at the midpoint `c` of each, and `r = x - c`, exact:

    w = r²;  P = 1 + 2w/21;  Q = 1 + 3w/7 + w²/105;  h = -w·(1/3 + w/105)      tanh r ≈ r·P/Q, h = P - Q
    v = T·r;  g = (h - v·P)/(Q + v·P)
    l = fma(A, r, fma(A·r, g, fma(r, Al, Tl)))
    y = T + l;  d = (T - y) + l                                                exact
    y, if |y| - (|d| + 1.5·2^-53·|l| + 2^-100) = |y|

(for `x > 0`; the program puts the sign of `x` on `T`, `Tl` and `r`). It is the addition formula `tanh(c + r) = T + (1 - T²)·τ/(1 + T·τ)`, `τ = tanh r`, written as `A·r·(1 + g)`: `g` stays below `1/30`, so the rounding of the quotient and of its two sides costs a quarter of a unit of `l`. `T + l` is within `1.45·2^-53·|l| + 2^-101` of `tanh x` (`tq_err`, [`TanhQuickErr.lean`](../Mathri/Sinh/F64/CR/TanhQuickErr.lean)); the largest error found is 0.78 of the test's width. The gap below `|y|` is at most the gap above, so one subtraction tests both sides (`rn_gap`, `tqEnd_spec`). The kernel checks the table ([`tools/synth_tanh64_quick.py`](../tools/synth_tanh64_quick.py)) against the 256th powers of an exponential series (`tqTabOK`). Timings on an x86 machine: [exp2.md](exp2.md#its-effect-on-x86).

### On the tables of `cr`

With FMA, `p0` and the tiers below it run on the tables and reductions of [the first stages of `cr`](#the-first-stages-of-cr), with no axiom, and on nearly the whole range: `sinh` and `cosh` up to 620 (`p5`: 40), `tanh` up to 20, where its table ends. A range that stopped at 3.4 or 4, as that of `cr` does, had a vector with lanes on both sides run two programs. The earlier program of the family (above) takes what is left, by a call without the cold hint (`Mathri/Promise/Far.lean`), so that the lanes that need it run it together: `cosh_p2` for `cosh_p5`, `tanh_p2` for `tanh_p2_tab`, else `p0`.

* Past 3.4, `tp ∓ tm` is no longer exact. On `a = |x|`, `tp ≥ tm`, and a Fast2Sum gives what the sum rounds off, `d`, which takes the place of the missing addend in `l = fma(tp, qp, fma(∓tm, qm, d))` (`Mathri.Sinh.wideKerIR`; `wideSinhV`, `wideCoshV` in [`Wide.lean`](../Mathri/Sinh/F64/Wide.lean)).
* `cosh` takes a tiny `x` as `max(|x|, 2^-40)`. `sinh` and `tanh` have `cr`'s polynomial, `x + n`, from `2^-27` to `1/16` and answer `x` (`_in`: `x` and its neighbour) below (`Small.lean`). `tanh` answers `±1` (`_in`: `±[1 - 2^-53, 1]`) from 20 up (`TanhTail.lean`).
* In a vector, the table path and the polynomial take a constant in place of the lanes they do not answer (`maskShellIR` in `SmallFn.lean`): a product of subnormal numbers, or the square of a tiny one, goes through microcode on x86, even in a lane whose result is dropped.
* From 4 up, `tanh`'s rows are up to `1/2` wide and the errors of its polynomials grow, but the slope `A ≤ 3/7^⌊c⌋` falls faster: `Ts + l` is within `1.45·2^-53·|l| + 10·2^-64` of `tanh x` (`tqVB`, [`TanhQuickB.lean`](../Mathri/Sinh/F64/CR/TanhQuickB.lean)). `cr` reads the same table up to 4.

* `mathri_sinh_p0`, `mathri_cosh_p0` (`Mathri/Sinh/F64/P0/Hyp.lean`) and `mathri_tanh_p0` (`P0/TanhQuick.lean`) are the first stages without their rounding tests: `h + l` lies within `4.83·2^-63·cosh x` of `sinh x` or `cosh x`, and `Ts + l` within `1.45·2^-53·|l| + 2^-101` of `tanh x` below 4 (`tqV`), so the last addition is faithful (`add_faithful_big`). The largest errors against MPFR on 7·10^5 random inputs in each of eight ranges are 0.516, 0.502 and 0.508 ulp.
* `mathri_sinh_p5` and `mathri_cosh_p5` (`Mathri/Sinh/F64/P5/`) are within 32 ulp, on `17/256 ≤ |x| < 40` and `|x| < 40`. They read `2^(±n/512)/2` to nearest from the table of `exp_cr`, one word each, and apply the addition theorem in plain binary64:

      a = tp - tm,  b = tp + tm        (sinh; exchanged for cosh)
      y = fma(r, fma(r, fma(b·r, 1/6, a·C2), b), a)

  `C2 = 1/2 + 17·2^-30` spreads the error of `cosh r ≈ 1 + C2·r²` evenly, at most 13.6 ulp; the rest is the rounding of the table and of `a`, up to 16 times as large for `sinh` near `17/256`, where `tp` and `tm` cancel (`h5Sinh_spec`, `h5Cosh_spec`). The largest errors found are 16.3 and 14.8 ulp. `cosh_p5` runs in scalar code only: its SPMD versions are `cosh_p2`'s, whose latency is lower.
* `mathri_tanh_p2_tab` (`Mathri/Sinh/F64/P2/TanhTab.lean`) is within 4 ulp: `p0` without the low words of the table and without the parts of the quotient, `T ≈ tanh c`, `A ≈ 1 - tanh² c`, `r = x - c`,

      n = r·(1 + 2/21·r²),  q = 1 + r²·(3/7 + r²/105)
      y = T + A·n/(q + T·n)

  In exact numbers that is `p0`'s formula, whose error bound it takes (`tq_formula`, `tq_formulaB`). The largest error found is 1.02 ulp.

`cosh_p2` stays under the `_p2` to `_p5` names of the SPMD versions; `sinh_p2` and `tanh_p2` are work versions with FMA. In the directed modes the programs run `sha`, `cha` and `tha` as before (`Mathri/Sinh/F64/AnyMode/TabInst.lean`).

### The second stages of `cr`

With `a = |x|` and the double-double kernel that [`expm1`](expm1.md#the-second-stage-of-cr) uses, at `a` and `-a` ([`MidFn.lean`](../Mathri/Sinh/F64/CR/MidFn.lean)):

    P + p ≈ e^a/2;  M + m ≈ e^-a/2
    D + d = (P - M) + (p - m)  ≈ sinh a;   C + c = (P + M) + (p + m)  ≈ cosh a      Fast2Sum
    sinh:  S = D,  T = d;    cosh:  S = C,  T = c;    g = C·2^-69
    tanh:  S = D/C,  T = (fma(-S, C, D) + fma(-S, c, d))/(C + c);    g = 2^-69
    S + (T - g), if it equals S + (T + g);  then the sign of x for sinh and tanh

`D + d` and `C + c` are within `0.65·2^-70·(P + M)` (`midPair_spec`), and tanh's `S + T` within `1.42·2^-70` (`midQ_real`). On a cloud x86 machine (Xeon at 2.1 GHz) a call that fails the first test takes 20–30 ns with this stage, against 100–250 ns when the third follows at once. No axiom (`midSinhFn_spec`, `midCoshFn_spec`, `midTanhFn_spec`).

### `cosh`: correct rounding

`mathri_cosh_cr` (`Mathri.Sinh.F64.CR.Inst`) runs `p0`'s shell with one more branch, `|x| < 2^-26` giving `1` (`roundAt_cosh_tiny`), and on `a = |x|` a fast path, Ziv's test, and on failure an accurate path on integers (`Mathri/Sinh/F64/CR/`).

The fast paths are `p0`'s middle and big paths with their last addition left out, a pair `(h, l)` within `3·2^-64·cosh a` with `|l| ≤ (2^-12 + 2^-20)·cosh a` (middle, `chMid_real62`, `chMidCR_spec`), or within `(0.85·2^-61 + 2^-74)·cosh a` with `|l| ≤ (2^-11 + 2^-18)·cosh a` (big, `chSq_real61`, `chBigCR_spec`, the word scaling `chScaleRN`). Ziv's test is `exp2`'s with the width `κ = 2^-62` (middle) or `2^-61` (big) (`ch_zivG` in `Ziv.lean`): `e = RN(h·κ)`, and when the words of `RN(h + RN(l - e))` and `RN(h + RN(l + e))` agree they are `RN(cosh a)`, as long as the error, plus `2^-53·|l|` for the roundings of `l ± e`, stays below `(1 - 2^-9)·κ·cosh a`. The accurate path then runs on about 0.25% of `|x| ≤ π/2` and 0.56% of `[26, 700]`, against 14–19% with the earlier `2^-56`.

The accurate path (`Acc.lean`, the straight-line word program `LinAcc.lean`, the cold C function `cosh_accurate`) runs `exp`'s integer reduction on `a` and on `-a`, `Y± ≈ (±a/log 2 + 2048)·2^128` from below (`ae64Red_spec_abs`), and `exp2`'s integer kernel on both, `N± = 2^128 + R± ≈ 2^(±X - ie±)·2^128`. With `d = ie⁺ - ie⁻`,

    T = R⁺ + ⌊N⁻·2^(160 - d)/2^160⌋          2^128 + T ≈ (e^a + e^-a)·2^(128 - ie⁺)

and `exp2`'s output rounds `2^128 + T` (halved when it reaches `2^129`) straight to the word of the result. It is within `2^-123·cosh a` of `cosh a` (`chAcc_spec`; `AccKer.lean`, `AccT.lean`, `AccSpec.lean`), so by the axiom it is `RN(cosh a)` (`chAccPathF_spec`).

`Mathri.TMD.cosh_tmd` ([`Mathri/Sinh/F64/CR/TMD.lean`](../Mathri/Sinh/F64/CR/TMD.lean)): for a finite `x` with `|x| ≥ 2^-26` and `cosh x < 2^1024`, every real within `2^-118·cosh x` of `cosh x` rounds to nearest as `cosh x`. [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) recomputes CORE-MATH's list of hard cases (`src/binary64/cosh/cosh.wc`) with MPFR, and the `2^20` words on each side of the branch points: the closest is `0x1.ea5f2f2e4b0c5p+1`, at `2^-110.65·cosh x`. The theorem is `coshCRFn64_spec` (`FastSpec.lean`).

### `sinh`: correct rounding

`mathri_sinh_cr` (`Mathri.Sinh.F64.CR.Inst`, the files `Mathri/Sinh/F64/CR/Sinh*.lean`) returns `x` below `2^-26` (`roundAt_sinh_tiny`) and otherwise runs `p0`'s paths with their last addition left out and Ziv's test: the polynomial now below `1/16` (`shPolyCR_spec`), the difference of the two `exp` kernels below `26` (`shMidCR_spec`) and `cosh`'s big path, with its width `2^-61` and `ch_zivG`, up to the overflow word (`shBigCR_spec`). The shell takes the three paths' specifications (`sinhCRG_spec`).

On the first two paths the error does not follow `sinh a`, so neither does the width of the test, `e` in `RN(h + RN(l ± e))` (`ziv_e` in `Ziv.lean`: the words agree only on `RN(y)` when `e` covers the error and `2^-53·(|l| + e)`):

* the polynomial's error is that of `n ≈ a³/6`, within `(2^-53 + 2^-57)·a³` (`shCR_outer`), so `e = RN(n·2^-50)`, about `2^-52.6·a²·sinh a`;
* the middle path's error is `3·2^-64·(A + B)` with `A = e^a/2` and `B = e^-a/2` (`shMidCR_real`), which does not shrink with `A - B`, so `e = RN(P·2^-61)` with `P ≈ A`, about `2^-61/(1 - e^(-2a))·sinh a`: `2^-57.9` at `a = 1/16`, `2^-60.8` at `a = 1`.

The accurate path then runs on 0.92% of `|x| ≤ π/2` (0.03% of `[2^-26, 1/16]` log-uniform, 3.4% of `[1/16, 1/8]`, 0.65% of `[1/2, 2]`), against about 18% with the earlier width `h·2^-56`.

On failure it runs one of two accurate paths on integers, both cold C functions:

* `sinh_accurate_small`, on `[2^-26, 1/16)`: the odd series of `sinh` to eight terms by Horner's scheme in `atan`'s fixed point `2^190`, rounded by `atan`'s output (`SinhAccS.lean`, `SinhLinAccS.lean`): within `2^-120·sinh a` (`shAccSV_real`). There `e^a - e^-a` would lose the bits that the series keeps.
* `sinh_accurate`, from `1/16` up: as `cosh`'s accurate path, `exp`'s integer reduction on `a` and `-a` and `exp2`'s integer kernel on both, but the difference `D = N⁺ - ⌊N⁻/2^d⌋` in `[2^124, 2^129)`, rounded by `atan`'s output on `D·2^61` with `ie⁺` added to the exponent field (`SinhAccB.lean`, `SinhLinAccB.lean`): within `2^-118·sinh a` (`shBD_real`, `shAccB_spec`).

`Mathri.TMD.sinh_tmd` ([`Mathri/Sinh/F64/CR/SinhTMD.lean`](../Mathri/Sinh/F64/CR/SinhTMD.lean)): for a finite `x` with `|x| ≥ 2^-26` and `|sinh x| < 2^1024`, every real within `2^-118·|sinh x|` of `sinh x` rounds to nearest as `sinh x`. [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) finds CORE-MATH's list (`src/binary64/sinh/sinh.wc`) no closer than `2^-110.09`, at `0x1.897374d74de2ap-13`. The theorem is `sinhCRFn64_spec` (`SinhFastSpec.lean`).

### `tanh`: correct rounding

`mathri_tanh_cr` (`Mathri.Sinh.F64.CR.Inst`, the files `Mathri/Sinh/F64/CR/Tanh*.lean`) keeps `p0`'s shell and thresholds: `x` below `2^-27` (`thCR_tiny`) and `±1` from `0x40330fc1931f09ca` up (`thCR_one`). Both fast paths keep their pairs before the last rounding and run Ziv's test (`ziv_e`, `thPolyCR_spec`, `thExpCR_spec`):

* below `1/8`: the polynomial pair `(a, l)` with `l = RN(az·h) < 0` and width `e = RN(l·(-11/2^53))` (following `|l| ≈ a³/3`, so tight for small `a`);
* from `1/8` up: the exp path's one-division reciprocal quotient `inv = 1/dh`, `q0 = nh·inv`, `ql = (fma(-q0, dh, nh) + fma(-q0, dl, nl))·inv`, within `31·2^-69` (`ThND`) of `(nh + nl)/(dh + dl)` and of `tanh a`, tested with constant width `2^-64` (FMA) or `2^-63` (without FMA).

On failure both call one cold C function, `tanh_accurate`, on the word of `a` (polynomial range) or of `-2a` (`exp` range), which works in `atan`'s fixed point `2^190`:

* the listed hard word returns its listed result;
* a positive word: the series of `sinh` and of `cosh` and their quotient (`TanhAccSer.lean`, `TanhLinSer.lean`);
* a negative word: `P ≈ e^(-2a)·2^197` from `exp`'s integer reduction and `exp2`'s integer kernel, and `(2^197 - P)/(2^197 + P)` (`TanhAccExp.lean`, `TanhLinExp.lean`);

each quotient by a Newton reciprocal (`TanhLinDiv.lean`) and rounded by `atan`'s output, within about `2^-121·tanh a` (`thCRDiv_spec`, `thAccPoly_spec`, `thAccExp_spec`).

`Mathri.TMD.tanh_tmd` ([`TanhTMD.lean`](../Mathri/Sinh/F64/CR/TanhTMD.lean)): for a finite `x` from `2^-26` to below `0x40330fc1931f09ca`, every real within `2^-118·tanh x` of `tanh x` rounds to nearest as `tanh x`, except `0x1.e0000000000e1p-22`, whose rounding is listed (`0x3e9dfffffffffeaf`): it comes within `2^-132.43` of a midpoint. [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) finds no other input of CORE-MATH's list (`src/binary64/tanh/tanh.wc`) or around the branch points within `2^-118`. On `[2^-27, 2^-26)` the bracket is proved, not assumed (`thCR_b27`). The theorem is `tanhCRFn64_spec` (`TanhSpec.lean`).

### Faithful, with no axiom

Every branch is within `2^-54` of its function relatively before the last rounding, or is `x` or `±1` within `2^-53`, so `sinh_p0`, `cosh_p0` and `tanh_p0` are faithful with no axiom (`sinhFn64_spec`, `coshFn64_spec` and `tanhP0Fn64_spec`: the programs `Mathri.Sinh.F64.Inst` and `Mathri.Sinh.F64.P0.GenTanh`). The FMA is used by the kernel of `exp` and, outside it, by `lo` of `cosh`'s big path, and by `tanh`'s polynomial and quotient.

### `p2`

`mathri_cosh_p2`, `mathri_sinh_p2` and `mathri_tanh_p2` (`Mathri.Sinh.F64.P2.Inst`, the files `Mathri/Sinh/F64/P2/`) are within 4 ulp. They run `exp_p1`'s reduction by multiples of `log 2/256` and its table ([exp.md](exp.md#p1)) where the function is not tiny, huge or special, and call `p0` as a cold function (`*_slow`) elsewhere. The kernel (`h2KerF`, `Kernel.lean`, `KerPoly.lean`) gives, for `a = |x| < 26`, `tp = 2^(k-1)·T[j]` from the words, `tm` its counterpart for `-a` (the word `0x866fffffffffff00 - sb`), and `pp = E + O ≈ e^z - 1`, `pm = E - O ≈ e^-z - 1` from the even and odd parts of `exp`'s polynomial of degree 5 in the reduced `z`, so `tp·(1 + pp)` and `tm·(1 + pm)` are within `(65/64)·2^-53` of `e^a/2` and `e^-a/2`, relatively (`h2Ker_spec`):

    cosh, a < 26:          S = tp + tm,  Sl = (tp - S) + tm               Fast2Sum, exact
                           y = S + fma(tp, pp, fma(tm, pm, Sl))
    sinh, a < 1/2:         w = a·a,  y = fma(a·w, P(w), a)                 P: Horner, FMA, S3 … S13
    sinh, 1/2 ≤ a < 26:    D = tp - tm,  Dl = (tp - D) - tm               Fast2Sum, exact
                           y = D + fma(tp, pp, fma(-tm, pm, Dl))
    tanh, a < 9/16:        w = a·a,  N = P(w),  D = 1 + w·Q(w)            Horner, FMA
                           y = fma(a·w, N/D, a)
    tanh, 9/16 ≤ a < 19:   exp_p1's kernel on 2a: t = 2^k·T[j],  p ≈ e^z - 1
                           d = fma(t, p, t + 1),  y = 1 - 2/d             ≈ 1 - 2/(e^2a + 1)

and `p0` below `2^-27` (`sinh`, `tanh`), from `26` (`cosh`, `sinh`) or `19` (`tanh`) up, and on `±∞` and NaN; `sinh` and `tanh` put the sign back (`h2Sgn_spec`, `Odd.lean`).

* `cosh` (`h2Ch_spec`, `Cosh.lean`): `cosh a ≥ 1` and both halves are positive, so their errors add to `2·(65/64)·2^-53·cosh a`, plus the roundings: 3 ulp.
* `sinh` above `1/2` (`h2Sh_spec`, `SinhExp.lean`): `tm < tp`, so the Fast2Sum of the difference is exact (`h2F2d`), and the error, which follows `cosh a`, is below `3.5·2^-53·sinh a` because `coth a ≤ 2.17` there: 4 ulp. Below `1/2` the Taylor series to `a^13`, its coefficients within `2^-56` of `1/k!` (`h2ShPoly_spec`, `SinhPoly.lean`): 2 ulp.
* `tanh` below `9/16` (`h2ThPade_spec`, `TanhPade.lean`): `a + a·s·P(s)/D(s)`, `s = a²`, is the `[9/8]` Padé approximant of `tanh` with `P` of degree 3 and `D` of degree 4 in `s`, rounded to binary64, within `a·s/2^54` of `tanh a` (`h2_pade_approx`, `PadeApprox.lean`): the identity `sinh·D - a·(D + s·P)·cosh = a·s·E(s)` on Taylor's polynomials to degree 19 is checked by `ring` and `|E| ≤ 2^-55` by `norm_num` (the generated `PadeCert.lean`). `N/D` is within `1.19·2^-53` of `P/D` and its rounding within `1.54·2^-53`, and `a·s ≤ 0.36·tanh a`: 3 ulp. Above `9/16`, `exp_p1`'s `p` is within `3·2^-56` of `e^zt - 1` (`h2Q_round`, `TanhQ.lean`), `d` within `1.38·2^-53` of `e^2a + 1` (`h2HalfE`), and `2/d ≤ 0.49`, so `1 - 2/d` is within 3 ulp of `tanh a` (`h2ThExp_spec`, `TanhExp.lean`).

The proofs take `p0` as any faithful program (`h2CoshFn_spec`, `h2SinhFn_spec`, `h2TanhFn_spec`). The coefficients are generated by [`tools/synth_sinh64_p2.py`](../tools/synth_sinh64_p2.py) (`Data.lean`, `PadeCert.lean`). Against MPFR on 10^6 random inputs per range the largest errors are 1.04 ulp (`cosh`), 1.44 (`sinh`, on the exp path) and 1.73 (`tanh`, just above `9/16`). They use FMA; without it they run their FMA-free variants ([`p2` without FMA](#p2-without-fma)).

### Without FMA

Without FMA the functions run the programs of the next section. Those call, for what they leave, the six earlier programs with three changes (`Mathri/Sinh/F64/NoFma.lean`, the paths in `Mathri/Sinh/F64/NoFma/Fn.lean` and `Mathri/Sinh/F64/CR/NoFma/Fn.lean`):

* The kernel of `exp` is its FMA-free one ([exp.md](exp.md#without-fma), `efnKer64`), which meets the same `44·2^-69`. The proofs of the paths take any kernel that meets it (`ChKerGood`), so they apply unchanged.
* `lo` of the big path of `cosh` and `sinh`, `th² - RN(th²)`, is Dekker's product, exact as the FMA's was (`SqGood dkE`).
* `tanh`'s polynomial is Horner's scheme without FMA (`nfThPoly_spec`, `nfThPolyCR_spec`), and the one-division exp quotient forms `nh - q0·dh` from split products, within `2^-68` instead of exact (`nfThDivF_good`, `nfThDivCRF_good`, in `Mathri/Sinh/F64/NoFma/{Poly,Div}.lean`). Both stay within the faithful margin and within the `|l|·11/2^53` (polynomial) and `2^-63` (exp) widths of Ziv's test and `tanh_in`.

On random inputs against MPFR the largest errors without FMA are 0.5002 (`cosh_p0`), 0.6884 (`sinh_p0`) and 0.5257 ulp (`tanh_p0`), and the `cr` programs round every CORE-MATH hard case correctly.

#### On the tables without FMA

`mathri_<f>_p0`, `_in` and `_cr` without FMA (`Mathri/Sinh/F64/{P0,IN,CR}/NoFma/Gen{Sinh,Cosh,Tanh}.lean`) run the kernels [on the tables of `cr`](#on-the-tables-of-cr) with every FMA replaced by a product and a sum. The products that needed the FMA's exactness are arranged so that they are exact or small:

* The reduction of `sinh` and `cosh` takes `log 2/512` with 34 bits, so that `n·L2H` and `a - n·L2H` are exact up to 620 (`nfRed_spec`, `NoFma/WideRed.lean`). The low part of the reduction rounds once more, at the scale of `r`. `h + l` is within `5.56·2^-63·cosh a` of the result, `4.83` with FMA (`nfSinhV`, `nfCoshV`, `NoFma/Wide.lean`).
* `tanh`'s `r = x - c` is exact as before. `A·r` is no longer added exactly: `Ts + l` is within `2.7·2^-53·|l| + 2^-100` of `tanh x` below 4 and `2.7·2^-53·|l| + 11·2^-64` up to 20 (`tqVN`, `tqVBN`, `NoFma/TanhKer.lean`), `1.45·2^-53·|l|` with FMA. `|l|` is at most `T/49`, so `p0` stays faithful.

`p0` and `_in` are the programs with FMA with the kernel as a parameter (`WideSel.lean`, `TanhSel.lean`); the widths of the neighbour tests grow with the errors (7/512 of a unit for `cosh`, `S·0x1.ap-61` for `sinh`, `|l|·3.75·2^-53 + 2^-98` for `tanh`, from 4 up `+ 11.5·2^-64`). `cr` has a first stage only, on the whole range of the kernel, in front of the earlier program:

    sinh, cosh:  h + l, if h + (l - g) = h + (l + g),  g = S·0x1.ap-61         1/16 (cosh: 2^-26) ≤ |x| < 620
    tanh:        y, if |y| - (|d| + E) = |y|,  E = |l|·2.75·2^-53 + H          1/16 ≤ |x| < 20

(`CR/NoFma/HypQuick.lean`, `TanhQuick.lean`; `H` is the constant of `tanh_in`'s test.) Against MPFR on 7·10^5 random inputs in each of eight ranges the largest errors of `p0` are 0.516 (`sinh`), 0.502 (`cosh`) and 0.513 ulp (`tanh`); `_in` and `cr` have no failure there nor on CORE-MATH's hard cases, for `_in` with their neighbours.

#### `p2` without FMA

`Mathri.Sinh.F64.P2.NoFma.{cosh,sinh,tanh}_p2NoFma` ([`Mathri/Sinh/F64/P2/NoFma/`](../Mathri/Sinh/F64/P2/NoFma/)) are the `p2` programs with each FMA replaced by a product and a sum, and the FMA-free `p0` (above) as their cold call (`<f>_p2_nf_slow`). Each is within 4 ulp with no axiom, as with FMA:

    kernel:   s = RN(RN(a·INV) + SH),  z = (a - n·L2H) - n·L2L             exp_p1's FMA-free reduction (exp.md)
              e2 = w·(w·C4 + C2),  o = (z·w)·(w·C5 + C3) + z                products and sums
    cosh:     y = S + (tp·pp + (tm·pm + Sl))
    sinh:     y = D + (tp·pp + (Dl - tm·pm)),  1/2 ≤ a < 26
              y = (a·w)·P(w) + a,  P by products and sums,  a < 1/2
    tanh:     y = (a·w)·(N/D) + a,  N, D by products and sums,  a < 9/16
              y = 1 - 2/(E + 1),  E = exp_p1's FMA-free fast path on 2a,  9/16 ≤ a < 19

* A product and a sum, `RN(RN(a·b) + c)`, is within `u·|a·b + c| + 2u·|a·b| + 2^-198` of `a·b + c`: the FMA's error and the product's rounding (`h2nMadd`, `h2nMsub`, `Err.lean`). Every product the programs replace is small against the sum it enters, so the bounds of the FMA programs hold with small margins: the kernel's `pp`, `pm` within `2^-60` (`h2nPm_spec`, `KerPoly.lean`, on `z` within `2^-63 + 2^-72` of the reduced argument), the kernel within `(65/64)·2^-53` relatively (`h2nKer_spec`, `Kernel.lean`), `cosh` 3 ulp (`h2nCh_spec`), `sinh` 4 ulp from `1/2` up (`h2nSh_spec`: `0.007·2^-53·sinh a` more than with FMA) and 2 ulp below (`h2nShPoly_spec`, `1.82·2^-53·a`), `tanh` 3 ulp below `9/16` (`h2nThPade_spec`, `2.26·2^-53·tanh a`).
* `tanh` from `9/16` up does not take `exp_p1`'s kernel apart: `E` is within 2 ulp of `e^2a` (`Mathri.Exp.efP1nFast_spec`), at most `4·2^-53·e^2a` relatively; `E + 1` is within `5.0001·2^-53` of `e^2a + 1`, `2/(E + 1)` within `2.5002·2^-53` of `2/(e^2a + 1) ≤ 1/2`, and `y` within `3.6·2^-53` of `tanh a`, where an ulp is `2^-53`: 4 ulp (`h2nThExp_spec`, `TanhExp.lean`).

The proofs take the FMA program's shells (`h2CoshG_spec`, `h2SinhG_spec`, `h2TanhG_spec`) with the new paths. Against MPFR on 3.2·10^6 inputs per class (`tools/check_c64.py`, `NOFMA=1`) the largest errors are 1.03 ulp (`cosh`), 1.44 (`sinh`) and 1.69 (`tanh`); the SPMD versions agree bit for bit, the rounding-mode guard and the flags hold, and the C agrees with FloatLib's semantics on 60,042 inputs.

On an x86-64 desktop (Windows, gcc 15, `-O3 -march=native`), in ns, latency / throughput, the minimum of three alternating runs (the machine was loaded: the runs of most cells differ by more than 15%):

| Function | without FMA | with FMA | FMA-free `p0` | libm |
|---|---|---|---|---|
| `cosh_p2` | 10.9 / 2.64 | 10.7 / 2.04 | 14.5 / 6.28 | 19.9 / 7.76 |
| `cosh_p2_x8` | 17.8 / 0.89 | 18.1 / 0.88 | 30.6 / 2.60 | |
| `sinh_p2` | 13.3 / 6.40 | 12.7 / 6.21 | 14.7 / 7.17 | 20.7 / 7.86 |
| `sinh_p2_x8` | 21.0 / 1.31 | 21.1 / 1.21 | 38.0 / 3.54 | |
| `tanh_p2` | 15.6 / 6.35 | 14.7 / 6.49 | 24.8 / 7.84 | 21.3 / 9.53 |
| `tanh_p2_x8` | 21.5 / 1.02 | 20.5 / 0.86 | 37.0 / 2.35 | |

The FMA-free `p0` of this table is the earlier program. The one [on the tables](#on-the-tables-without-fma) is faster than `sinh_p2` and `tanh_p2` in scalar code, where their names run it; the SPMD versions stay with `p2`, faster on four lanes (`rungAt` in [`Mathri/Registry.lean`](../Mathri/Registry.lean)). `cosh_p2` stays on both.

### Tests

`tests/random_hyp64.c`, run by `tools/check_c64.py`, checks each function against MPFR at 256 bits, with the error in ulps of the true value compared in MPFR: on every finite `x` where the result is finite, the result must be finite and within `2^p` ulp (`p = 0` here). Its input classes are random words, `2^[-30, 60]` log-uniform, `[-30, 30]`, `1 + [-2^-10, 2^-10]`, `|x| < 2^-20`, subnormals, a thousand words either side of the branch points (`1/8`, `26`, the overflow threshold, the word where `tanh` rounds to 1, `2^28`, `2^-26`, `1/2`, `1`, `2`, both signs), and fixed cases: `±0`, the extremes, `±∞` and NaNs, and the words around each threshold. The special inputs are checked to the bit (`±∞`, `±0`, the overflow of `sinh` and `cosh`). The largest errors measured are 0.6968 ulp for `sinh`, 0.5003 for `cosh` and 0.5254 for `tanh`. `mathri_cosh_cr` gives `RN(cosh x)` on every random input and on all 73,372 inputs of CORE-MATH's list (both signs), run by `tests/hard_sin64.c` with `-DMATHRI_TEST_COSH` when `COSH_WC` names the file; `mathri_sinh_cr` on all 581,078 of the list of `sinh` (`SINH_WC`), and `mathri_tanh_cr` on all 62,888 of that of `tanh` (`TANH_WC`).

## Directed rounding modes

`mathri_cosh_p0` and `mathri_sinh_p0` (with FMA) and their SPMD versions run, in round-down, round-up and round-toward-zero and on `|x| < 700` (read off the word, `wCoshAny`), a program of their own in the caller's mode, with no change of mode (`Mathri.AltMode64`, entries `Sinh.F64.AnyMode.Inst.cosh_p0` and `sinh_p0` of `Mathri.Registry.altModes64`, `MATHRI_RM_ALT64` in c/prelude.h); every other input, and round-to-nearest, goes to `p0`'s program, which keeps the overflow, `±∞` and NaN. Those programs ([`Mathri/Sinh/F64/AnyMode/`](../Mathri/Sinh/F64/AnyMode/), `chaFn` and `shaFn`) run the kernel of `exp_cr`'s directed fast path (`Mathri.Exp.acKer`, [exp.md](exp.md#directed-rounding-modes)), `th + fl` within `13·2^-65·th` of `e^a·2^-ie`, on `a = |x|`, and end with the correction of a double-double `h + l` (`Mathri.F64.fixDD`), faithful in a directed mode when `h + l` is within `(2^-54 - 2^-60)·|v|` of `v`:

    cosh, a < 2^-26:   fma(x, x, 1)
          a < 2^-11:   fixDD(1, a²·fma(a², C24, 1/2))
    sinh, a < 2^-26:   x
          a < 1/8:     fixDD(a, a·(a²·q)),  q: p0's odd polynomial to a^9 (S3 … S9)
    a ≤ 22:            kernels on a and -a;  D = 2^(ie2 - ie) by the words,  N = th2·D (exact)
                       h = th ± N,  e = (th - h) ± N,  l = fma(±fl2, D, fl) + e
                       fixDD(h, l)·2^ie·(1/2)
    otherwise:         fixDD(th, fl)·2^ie·(1/2)                           e^-a below 2^-63·e^a

In a directed mode `x·2^ie` by the word, `th2·D`, the scaling by `1/2` and the first step of Fast2Sum, `th - RM(th ± N)` (`Mathri.F64.f2s_first_onGrid`, `N ≤ th`), stay exact; every other rounding at most doubles its error, so `h + l` stays within the margin of `fixDD`: `Mathri.Sinh.cha_spec` (`CoshPath.lean`) and `sha_spec` (`SinhPath.lean`) make them faithful in round-down, round-up and round-toward-zero on `|x| < 700`, and `cosh_alt64_spec` and `sinh_alt64_spec` (`Inst.lean`) give `CoshSpec64` and `SinhSpec64` with `p = 0` in every mode. The FMA-free `p0` keeps the mode switch: Dekker's product is not exact in the directed modes.

`tools/check_c64.py` (`tests/random_hyp64.c` with `MATHRI_TEST_RMODE`) finds every result within an ulp in each mode, the SPMD versions equal to the scalar function and the flags unchanged; the largest errors are 1.0 ulp for `cosh` (at the tiny inputs, where `fma(x, x, 1)` rounds up to `1 + 2^-52`) and 0.71 for `sinh`. In round-down, round-up and round-toward-zero, with FMA, the scalar functions go from 138 / 141 (`cosh_p0`) and 145 / 147 cycles (`sinh_p0`, latency / throughput, Apple M4) to 70.6 / 14.2 and 74.2 / 16.1, against 57.3 / 15.3 and 61.8 / 16.7 in round-to-nearest; `_x8` from 242 / 29.2 and 269 / 33 to 154 / 15.1 and 194 / 18.8.

`mathri_tanh_p0` and `mathri_tanh_p2` (with FMA) do the same on `|x|` below `0x40330fc1931f09ca` (`19.06…`, where `p0` returns `±1`; `wTanhAny`, entries `Sinh.F64.AnyMode.TanhInst.tanh_p0` and `tanh_p2`), with the program `thaFn` ([`Mathri/Sinh/F64/AnyMode/TanhFn.lean`](../Mathri/Sinh/F64/AnyMode/TanhFn.lean)) printed as `mathri_tanh_<acc>_any`:

    a < 2^-26:   x                                   (underflow flag as p0)
    a < 1/8:     fixDD(a, a·(a²·q)),  q: p0's odd polynomial
    otherwise:   A = e^-2a/2 from exp_cr's directed kernel, th + fl within 13·2^-65·th
                 (nh + nl)/(dh + dl) ≈ (1/2 - A)/(1/2 + A) by one division and two FMA remainders
                 fixDD(q, ql)

`tha_spec` (`TanhPath.lean`) makes it faithful in round-down, round-up and round-toward-zero below the bound (the quotient within `2^-60` relatively, `thaRatio_real` in `TanhNDErr.lean`), and `tanh_alt64_spec` (`TanhInst.lean`) gives `TanhSpec64` with `p = 0` in every mode, and so the `p = 2` of `tanh_p2`. In round-down, round-up and round-toward-zero, with FMA, `tanh_p0` goes from 166 / 166 to 91.3 / 16.1 cycles and `_x8` from 257 / 30.7 to 189 / 15.4.

## Interval versions

With FMA, `mathri_sinh_in`, `mathri_cosh_in` and `mathri_tanh_in` (`Mathri.Sinh.F64.IN.GenSinh`, `GenCosh` and `GenTanh`) begin with the kernels [of `p0`](#on-the-tables-of-cr), on the same ranges, and the neighbour test ([optimizing.md](optimizing.md)), with no axiom: for the kernel value `h + l`, `lo = h + (l - w)` and `hi = h + (l + w)` are the ends when they are adjacent in one binade.

    cosh:  w = half a unit of S, less 6/512 of it                        (`Mathri.F64.nbr_ab`)
    sinh:  w = half a unit of h, less S·0x1.64p-61, S ≈ cosh x           (`Mathri.F64.nbr_abg`)
    tanh:  w = half a unit of T, less |l|·2.5·2^-53 + 2^-99, from 4 up + 10.5·2^-64

For `sinh` and `tanh` the error against the unit changes much over the range, so `w` takes the bound of each input (`Mathri/F64/NbrG.lean`). For `sinh` and `tanh`, `2^-27 ≤ |x| < 1/16` has its own path: the neighbour test on `x + n`, `n` the polynomial of `cr`, with `w` half a unit of `x`, less 16/512 of it (`smallSinhIn_spec`, `smallTanhIn_spec`). The inputs that the tests reject, and those outside the ranges, run the programs described below, the first called cold. Without FMA the same holds with [wider tests](#on-the-tables-without-fma).

`mathri_sinh_in`, `mathri_cosh_in` and `mathri_tanh_in` of `Mathri/Sinh/F64/IN/Inst.lean` (theorems `Mathri.Sinh.F64.IN.Inst.sinh_in`, `cosh_in`, `tanh_in`) return an enclosure `[lo, hi]` of f(x) with no finite binary64 strictly inside (`SinhSpec64In`, `CoshSpec64In`, `TanhSpec64In`). They share one shell on `a = |x|` (`Mathri.Sinh.hypInFnG`): a binary64 `z` that truncates f(a) strictly (`TruncOK`: RZ(f(a)), or f(a) itself), then `endsSF(±z, bits(±z))`, with the sign of `x` for `sinh` and `tanh`:

    |x| < 2^-26     sinh: endsSF(x, bits(x)) = [x, x⁺] for x > 0        (sinh x - x has the sign of x)
                    tanh: endsSF(x, bits(-x)) = [x⁻, x] for x > 0       (tanh x - x that of -x)
                    cosh: [1, 1⁺]                                       ([x, x] at ±0 for sinh and tanh)
    the fast paths  cr's, up to the pair (h, l) of Ziv's test; y = h + l, d = (h - y) + l:
                    |d| > |W| → z = y stepped toward zero when d has the other sign (`zStepW`),
                    W the width of cr's test (`RN(l·(-11/2^53))` / `2^-64` (or `2^-63` without FMA) for tanh)
                    otherwise the accurate path of cr, truncated toward zero (`atan`'s `arcOutZ`)
    sinh, cosh: from the overflow word, z = the largest finite binary64 (`[max, +∞]`)
    tanh: from 19, z = 1 - 2^-53 (`[1 - 2^-53, 1]`), and [±1, ±1] at ±∞

The tiny and big branches need no axiom (`Mathri/Sinh/F64/IN/{Tiny,Big}.lean`). Neither does the fast test: it asks of `(h, l)` what Ziv's test of `cr` asks (`Mathri.Sinh.zStepW_ok`: `|h + l - f| ≤ 2^-57·|f|`, `|l| ≤ |f|/8`, and a width above the error). The accurate paths compute the same values as `cr`'s, within 2<sup>-118</sup>·f(a) of f(a), and truncate them (`sinh_accurate_small_in`, `sinh_accurate_in`, `cosh_accurate_in`, `tanh_accurate_in`); behind them, the listed exceptions of the axioms return their stated ends.

The axioms (`Mathri.TMD.sinh_in_tmd`, `cosh_in_tmd`, `tanh_in_tmd` in [`Mathri/Sinh/F64/IN/TMD.lean`](../Mathri/Sinh/F64/IN/TMD.lean)) are the `cr` axioms with binary64 numbers in place of midpoints, at 2<sup>-118</sup>·|f(x)|, from 2<sup>-26</sup> up, with 2, 8 and 2 listed exceptions: the families `1.875·2^-k` (`sinh`, `tanh`) and `1.5·2^-k`, `1.125·2^-k`, … (`cosh`), where the first terms of the series are nearly a binary64, the closest at 2<sup>-142.23</sup> (`cosh`, `0x1.7fffffffffff7p-23`). `tools/tmd_hyp64.c in` checks them, and every other input of CORE-MATH's lists and of 2<sup>20</sup> words on each side of the branch points.

The fast test of `tanh_in` and Ziv's test of `tanh_cr` share the same tightened bounds (`|l|·11/2^53` on the polynomial path, `2^-64` with FMA and `2^-63` without FMA on the exp path), keeping accurate-path fallbacks under 0.1% on `|x| ≤ π/2` (down from ~19% with the earlier `h·2^-56`).

Without FMA, those programs of `sinh_in` and `cosh_in` run the kernel of `exp` without FMA and Dekker's square, as `cr` does, and that of `tanh_in` the FMA-free polynomial and quotient of `cr` (`Mathri/Sinh/F64/IN/NoFma/`).

`tests/random_hyp64.c` with `-DMATHRI_TEST_IN` checks that both ends are RD and RU of f(x) on every random input, and `tests/hard_sin64.c` on CORE-MATH's lists with their neighbours, with and without FMA; the SPMD versions agree with the scalar ones lane by lane.

`Mathri.Registry.dirs64` has `mathri_sinh_cr`, `mathri_cosh_cr` and `mathri_tanh_cr` take the directed rounding modes from them: in RD, RU and RZ, `cr` returns the end of `mathri_<f>_in` the mode selects (`Mathri.Dir64.isRound`), on the domain of `cr`'s promise (`|sinh x| < 2^1024`, `cosh x < 2^1024`, every finite `x` for `tanh`). The round-to-nearest path is unchanged. `tests/random_hyp64.c` with `-DMATHRI_TEST_DIR` calls `cr` in each of the three modes on every random input against MPFR, overflows and special inputs included; `tests/hard_sin64.c` does so on CORE-MATH's lists with their neighbours.
