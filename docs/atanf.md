# `mathri_atanf_*`, `mathri_asinf_*`, `mathri_acosf_*`: binary32 inverse trigonometric functions

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `atanf` | [-π/2, π/2] | 48.1 / 15.9 | 48.3 / 15.8 | 48.4 / 15.9 | 48.4 / 15.9 |
| | All (log-uniform) | 31.7 / 20.5 | 31.8 / 20.5 | 31.8 / 20.7 | 31.9 / 20.6 |
| glibc `atanf` | [-π/2, π/2] | 74.5 / 26.6 | 78.7 / 26.6 | 78.4 / 26.7 | 78.7 / 26.7 |
| | All (log-uniform) | 34.2 / 24.3 | 34.4 / 24.1 | 34.4 / 24.3 | 34.4 / 24.3 |
| musl `atanf` | [-π/2, π/2] | 71.1 / 28.3 | 71.7 / 27.4 | 71.5 / 27.2 | 71.6 / 27.3 |
| | All (log-uniform) | 29.4 / 20.4 | 29.2 / 19.5 | 29.2 / 19.5 | 29.2 / 19.5 |
| LLVM-libc `atanf` | [-π/2, π/2] | 77.8 / 19.6 | 77.7 / 19.1 | 77.7 / 19.1 | 77.7 / 19.1 |
| | All (log-uniform) | 40.6 / 22.3 | 40.9 / 21.8 | 40.8 / 21.7 | 40.7 / 21.8 |
| CORE-MATH `atanf` | [-π/2, π/2] | 62.6 / 20.5 | 62.7 / 20.6 | 62.6 / 20.6 | 62.6 / 20.5 |
| | All (log-uniform) | 33.5 / 21.1 | 33.5 / 21.1 | 33.5 / 21.0 | 33.6 / 21.0 |
| `mathri_atanf_cr` | [-π/2, π/2] | 50.6 / 7.7<br>(69.5 / 7.0) | 68.7 / 10.0<br>(69.5 / 7.0) | 68.7 / 10.0<br>(69.5 / 7.0) | 68.7 / 10.0<br>(69.5 / 7.0) |
| | All (log-uniform) | 50.5 / 21.6<br>(51.2 / 19.1) | 50.1 / 21.5<br>(50.4 / 19.7) | 50.4 / 21.1<br>(50.5 / 19.7) | 50.1 / 21.2<br>(50.6 / 19.7) |
| `mathri_atanf_cr_x4` | [-π/2, π/2] | 91.5 / 7.6<br>(91.1 / 7.6) | 92.0 / 7.6<br>(91.9 / 7.6) | 91.2 / 7.6<br>(91.5 / 7.6) | 91.3 / 7.6<br>(91.2 / 7.6) |
| | All (log-uniform) | 89.5 / 7.6<br>(89.6 / 7.6) | 89.6 / 7.6<br>(89.8 / 7.6) | 89.7 / 7.6<br>(89.8 / 7.7) | 89.8 / 7.6<br>(89.7 / 7.7) |
| `mathri_atanf_cr_x8` | [-π/2, π/2] | 118 / 7.4<br>(118 / 7.3) | 118 / 7.4<br>(118 / 7.4) | 118 / 7.4<br>(118 / 7.4) | 118 / 7.3<br>(144 / 15.0) |
| | All (log-uniform) | 118 / 7.4<br>(118 / 7.3) | 118 / 7.4<br>(118 / 7.4) | 118 / 7.3<br>(118 / 7.4) | 118 / 7.3<br>(144 / 14.9) |
| `mathri_atanf_cr_x16` | [-π/2, π/2] | 147 / 7.2<br>(147 / 7.3) | 148 / 7.3<br>(146 / 7.3) | 147 / 7.2<br>(146 / 7.3) | 146 / 7.3<br>(146 / 7.3) |
| | All (log-uniform) | 147 / 7.3<br>(147 / 7.4) | 146 / 7.2<br>(146 / 7.2) | 147 / 7.2<br>(147 / 7.3) | 146 / 7.3<br>(146 / 7.2) |
| `mathri_atanf_p0` | [-π/2, π/2] | 71.3 / 15.3<br>(59.8 / 10.2) | 85.5 / 17.2<br>(94.8 / 18.8) | 85.5 / 17.2<br>(95.4 / 18.8) | 85.5 / 17.2<br>(95.4 / 18.8) |
| | All (log-uniform) | 55.1 / 18.8<br>(50.5 / 18.5) | 63.3 / 19.7<br>(67.9 / 21.0) | 63.4 / 19.6<br>(67.8 / 20.8) | 63.3 / 19.7<br>(67.8 / 20.9) |
| `mathri_atanf_p0_x4` | [-π/2, π/2] | 79.0 / 9.1<br>(69.8 / 6.2) | 92.3 / 11.5<br>(104 / 13.4) | 92.4 / 11.5<br>(104 / 13.4) | 92.4 / 11.5<br>(104 / 13.4) |
| | All (log-uniform) | 85.3 / 8.1<br>(68.9 / 6.2) | 97.6 / 10.4<br>(109 / 11.7) | 97.5 / 10.4<br>(109 / 11.7) | 97.4 / 10.4<br>(109 / 11.7) |
| `mathri_atanf_p0_x8` | [-π/2, π/2] | 114 / 8.5<br>(97.9 / 6.3) | 131 / 11.2<br>(159 / 13.5) | 131 / 11.2<br>(159 / 13.5) | 131 / 11.3<br>(159 / 13.4) |
| | All (log-uniform) | 127 / 8.5<br>(97.7 / 6.5) | 143 / 11.1<br>(169 / 12.5) | 143 / 10.9<br>(169 / 12.6) | 143 / 11.0<br>(169 / 12.6) |
| `mathri_atanf_p0_x16` | [-π/2, π/2] | 162 / 8.5<br>(119 / 5.9) | 193 / 10.6<br>(246 / 13.4) | 193 / 10.5<br>(246 / 13.4) | 193 / 10.6<br>(246 / 13.4) |
| | All (log-uniform) | 176 / 8.8<br>(119 / 6.0) | 202 / 10.8<br>(249 / 13.1) | 202 / 10.8<br>(250 / 13.1) | 203 / 11.1<br>(250 / 13.1) |
| `mathri_atanf_p0_cells` | [-π/2, π/2] | 38.1 / 5.5<br>(—) | 69.2 / 9.0<br>(—) | 69.2 / 9.0<br>(—) | 69.1 / 9.0<br>(—) |
| | All (log-uniform) | 33.1 / 18.4<br>(—) | 49.3 / 20.0<br>(—) | 49.2 / 20.6<br>(—) | 49.2 / 20.2<br>(—) |
| `mathri_atanf_p1_x4` | [-π/2, π/2] | 51.5 / 3.0<br>(—) | 92.4 / 11.6<br>(—) | 92.4 / 11.6<br>(—) | 92.5 / 11.6<br>(—) |
| | All (log-uniform) | 52.6 / 6.8<br>(—) | 97.5 / 10.5<br>(—) | 97.6 / 10.5<br>(—) | 97.6 / 10.5<br>(—) |
| `mathri_atanf_p1_x8` | [-π/2, π/2] | 81.9 / 3.5<br>(—) | 145 / 11.7<br>(—) | 145 / 11.8<br>(—) | 145 / 11.7<br>(—) |
| | All (log-uniform) | 82.4 / 4.6<br>(—) | 159 / 11.4<br>(—) | 159 / 11.4<br>(—) | 158 / 11.4<br>(—) |
| `mathri_atanf_p1_x16` | [-π/2, π/2] | 81.7 / 3.3<br>(—) | 210 / 11.2<br>(—) | 210 / 11.2<br>(—) | 210 / 11.1<br>(—) |
| | All (log-uniform) | 86.5 / 3.8<br>(—) | 219 / 11.4<br>(—) | 219 / 11.4<br>(—) | 218 / 11.4<br>(—) |
| `mathri_atanf_p4_x4` | [-π/2, π/2] | 43.8 / 2.4<br>(—) | 92.4 / 11.6<br>(—) | 92.3 / 11.6<br>(—) | 92.6 / 11.6<br>(—) |
| | All (log-uniform) | 50.0 / 6.6<br>(—) | 98.0 / 10.5<br>(—) | 98.0 / 10.5<br>(—) | 97.7 / 10.4<br>(—) |
| `mathri_atanf_p4_x8` | [-π/2, π/2] | 66.7 / 2.6<br>(—) | 145 / 11.7<br>(—) | 145 / 11.7<br>(—) | 145 / 11.8<br>(—) |
| | All (log-uniform) | 72.5 / 4.0<br>(—) | 159 / 11.5<br>(—) | 159 / 11.4<br>(—) | 158 / 11.5<br>(—) |
| `mathri_atanf_p4_x16` | [-π/2, π/2] | 71.8 / 2.9<br>(—) | 210 / 11.2<br>(—) | 209 / 11.2<br>(—) | 209 / 11.2<br>(—) |
| | All (log-uniform) | 76.7 / 3.2<br>(—) | 220 / 11.4<br>(—) | 219 / 11.4<br>(—) | 218 / 11.4<br>(—) |
| `mathri_atanf_p6` | [-π/2, π/2] | 33.4 / 4.0<br>(—) | 69.2 / 9.0<br>(—) | 69.2 / 9.0<br>(—) | 69.2 / 9.0<br>(—) |
| | All (log-uniform) | 32.7 / 18.5<br>(—) | 49.2 / 20.3<br>(—) | 49.9 / 20.1<br>(—) | 49.7 / 20.2<br>(—) |
| `mathri_atanf_p13` | [-π/2, π/2] | 36.0 / 5.3<br>(53.7 / 6.8) | 84.9 / 18.6<br>(94.9 / 19.4) | 85.0 / 18.6<br>(94.8 / 18.8) | 84.9 / 18.6<br>(94.8 / 18.8) |
| | All (log-uniform) | 29.5 / 19.6<br>(46.5 / 17.5) | 61.8 / 20.9<br>(67.6 / 20.9) | 61.4 / 20.7<br>(67.9 / 20.9) | 61.8 / 20.7<br>(67.6 / 20.8) |
| `mathri_atanf_p13_x4` | [-π/2, π/2] | 39.7 / 2.1<br>(63.0 / 4.5) | 92.4 / 11.6<br>(104 / 13.4) | 92.4 / 11.6<br>(104 / 13.4) | 92.4 / 11.6<br>(104 / 13.4) |
| | All (log-uniform) | 47.4 / 6.5<br>(62.2 / 4.5) | 97.8 / 10.5<br>(109 / 11.7) | 97.9 / 10.4<br>(109 / 11.7) | 97.2 / 10.4<br>(109 / 11.7) |
| `mathri_atanf_p13_x8` | [-π/2, π/2] | 62.5 / 2.1<br>(89.1 / 4.5) | 145 / 11.5<br>(159 / 13.7) | 145 / 11.6<br>(159 / 13.6) | 145 / 11.5<br>(159 / 13.6) |
| | All (log-uniform) | 68.5 / 3.6<br>(88.8 / 4.5) | 158 / 11.4<br>(169 / 12.8) | 158 / 11.3<br>(169 / 12.8) | 158 / 11.5<br>(169 / 12.8) |
| `mathri_atanf_p13_x16` | [-π/2, π/2] | 65.8 / 2.3<br>(97.3 / 4.3) | 209 / 11.2<br>(245 / 13.1) | 209 / 11.1<br>(246 / 13.0) | 210 / 11.1<br>(247 / 13.2) |
| | All (log-uniform) | 69.6 / 2.8<br>(97.8 / 4.4) | 218 / 11.2<br>(250 / 13.1) | 219 / 11.2<br>(250 / 13.0) | 219 / 11.4<br>(250 / 12.9) |
| `mathri_atanf_in` | [-π/2, π/2] | 84.9 / 8.6<br>(84.7 / 8.5) | 84.2 / 8.5<br>(84.2 / 8.6) | 84.2 / 8.5<br>(84.2 / 8.6) | 84.2 / 8.5<br>(84.2 / 8.6) |
| | All (log-uniform) | 59.0 / 20.1<br>(58.9 / 20.4) | 59.3 / 20.1<br>(59.1 / 20.1) | 59.3 / 20.0<br>(59.1 / 20.0) | 59.3 / 20.1<br>(59.1 / 20.1) |
| `mathri_atanf_in_x4` | [-π/2, π/2] | 101 / 8.8<br>(101 / 8.8) | 101 / 8.8<br>(101 / 8.8) | 101 / 8.8<br>(101 / 8.8) | 101 / 8.8<br>(101 / 8.8) |
| | All (log-uniform) | 103 / 9.6<br>(103 / 9.6) | 103 / 9.6<br>(103 / 9.6) | 103 / 9.6<br>(102 / 9.6) | 103 / 9.6<br>(103 / 9.6) |
| `mathri_atanf_in_x8` | [-π/2, π/2] | 129 / 8.5<br>(129 / 8.5) | 129 / 8.7<br>(129 / 8.7) | 129 / 8.6<br>(129 / 8.6) | 129 / 8.6<br>(129 / 8.6) |
| | All (log-uniform) | 133 / 8.9<br>(133 / 9.0) | 133 / 9.1<br>(133 / 9.1) | 133 / 9.1<br>(133 / 9.1) | 133 / 9.0<br>(132 / 9.1) |
| `mathri_atanf_in_x16` | [-π/2, π/2] | 161 / 8.6<br>(160 / 8.5) | 160 / 8.5<br>(160 / 8.5) | 160 / 8.5<br>(161 / 8.4) | 160 / 8.5<br>(160 / 8.4) |
| | All (log-uniform) | 168 / 9.1<br>(168 / 9.1) | 168 / 9.0<br>(167 / 9.0) | 168 / 8.9<br>(168 / 9.0) | 168 / 9.0<br>(168 / 8.9) |
| Apple `asinf` | [-1, 1] | 48.1 / 18.4 | 48.0 / 18.4 | 48.0 / 18.4 | 48.1 / 18.4 |
| | All (log-uniform) | 21.8 / 9.7 | 21.8 / 9.7 | 21.8 / 9.7 | 21.8 / 9.7 |
| glibc `asinf` | [-1, 1] | 55.3 / 21.1 | 55.4 / 20.9 | 55.3 / 21.4 | 55.3 / 21.4 |
| | All (log-uniform) | 15.9 / 11.6 | 15.8 / 11.6 | 15.9 / 12.1 | 15.9 / 12.2 |
| musl `asinf` | [-1, 1] | 64.9 / 22.3 | 65.3 / 21.1 | 65.3 / 21.1 | 65.3 / 21.1 |
| | All (log-uniform) | 10.9 / 8.6 | 10.9 / 8.6 | 10.9 / 8.6 | 10.9 / 8.6 |
| LLVM-libc `asinf` | [-1, 1] | 55.5 / 23.9 | 55.5 / 23.8 | 55.5 / 23.8 | 55.5 / 23.8 |
| | All (log-uniform) | 13.5 / 5.8 | 13.6 / 5.9 | 13.6 / 5.9 | 13.6 / 5.9 |
| CORE-MATH `asinf` | [-1, 1] | 40.9 / 16.4 | 40.9 / 16.5 | 41.0 / 16.5 | 41.0 / 16.5 |
| | All (log-uniform) | 13.6 / 7.1 | 13.6 / 7.1 | 13.6 / 7.1 | 13.6 / 7.1 |
| `mathri_asinf_cr` | [-1, 1] | 46.1 / 8.0<br>(101 / 9.6) | 45.1 / 12.0<br>(101 / 9.6) | 45.1 / 12.0<br>(101 / 9.7) | 45.1 / 12.0<br>(101 / 9.6) |
| | All (log-uniform) | 21.2 / 8.6<br>(26.6 / 6.0) | 21.2 / 7.8<br>(26.6 / 6.0) | 21.1 / 7.8<br>(26.7 / 6.0) | 21.2 / 7.8<br>(26.7 / 6.0) |
| `mathri_asinf_cr_x4` | [-1, 1] | 61.8 / 7.7<br>(126 / 9.8) | 61.0 / 7.6<br>(125 / 9.7) | 61.0 / 7.6<br>(125 / 9.8) | 61.0 / 7.7<br>(125 / 9.8) |
| | All (log-uniform) | 46.2 / 5.5<br>(69.6 / 7.8) | 46.0 / 5.5<br>(69.4 / 7.8) | 46.4 / 5.5<br>(69.2 / 7.9) | 45.8 / 5.5<br>(69.2 / 7.8) |
| `mathri_asinf_cr_x8` | [-1, 1] | 95.3 / 7.7<br>(152 / 9.2) | 95.1 / 7.7<br>(152 / 9.3) | 95.4 / 7.9<br>(152 / 9.3) | 95.0 / 8.1<br>(152 / 9.3) |
| | All (log-uniform) | 85.0 / 6.7<br>(118 / 8.6) | 85.5 / 6.7<br>(118 / 8.6) | 85.3 / 6.7<br>(118 / 8.6) | 85.4 / 6.7<br>(118 / 8.6) |
| `mathri_asinf_cr_x16` | [-1, 1] | 141 / 7.7<br>(186 / 8.9) | 142 / 7.6<br>(186 / 8.9) | 142 / 7.6<br>(186 / 8.9) | 142 / 7.6<br>(186 / 8.9) |
| | All (log-uniform) | 128 / 6.9<br>(178 / 8.7) | 127 / 6.8<br>(178 / 8.7) | 128 / 6.8<br>(178 / 8.6) | 128 / 6.8<br>(178 / 8.7) |
| `mathri_asinf_p0` | [-1, 1] | 50.1 / 7.0<br>(54.7 / 9.5) | 44.3 / 14.0<br>(100 / 10.2) | 44.4 / 14.0<br>(100 / 10.2) | 44.5 / 14.0<br>(100 / 10.2) |
| | All (log-uniform) | 12.0 / 5.7<br>(12.5 / 5.8) | 20.6 / 9.8<br>(25.8 / 7.8) | 20.6 / 9.8<br>(25.8 / 7.8) | 20.6 / 9.8<br>(25.8 / 7.7) |
| `mathri_asinf_p0_x4` | [-1, 1] | 61.0 / 4.3<br>(66.3 / 5.4) | 60.8 / 7.7<br>(125 / 9.7) | 61.0 / 7.7<br>(125 / 9.7) | 60.6 / 7.7<br>(125 / 9.7) |
| | All (log-uniform) | 34.2 / 4.1<br>(35.9 / 4.3) | 44.4 / 5.8<br>(68.0 / 8.2) | 44.6 / 5.8<br>(68.0 / 8.2) | 44.5 / 5.8<br>(68.1 / 8.2) |
| `mathri_asinf_p0_x8` | [-1, 1] | 93.2 / 4.6<br>(94.4 / 5.7) | 109 / 8.5<br>(167 / 9.8) | 109 / 8.6<br>(166 / 9.8) | 109 / 8.6<br>(166 / 9.8) |
| | All (log-uniform) | 75.4 / 4.7<br>(76.7 / 5.2) | 101 / 7.7<br>(135 / 9.5) | 101 / 7.7<br>(135 / 9.6) | 102 / 7.7<br>(135 / 9.5) |
| `mathri_asinf_p0_x16` | [-1, 1] | 106 / 4.3<br>(112 / 5.3) | 157 / 8.1<br>(199 / 9.2) | 158 / 8.1<br>(199 / 9.2) | 157 / 8.0<br>(199 / 9.2) |
| | All (log-uniform) | 98.3 / 4.2<br>(107 / 5.0) | 143 / 7.6<br>(191 / 9.0) | 143 / 7.6<br>(190 / 9.1) | 142 / 7.6<br>(190 / 9.1) |
| `mathri_asinf_p0_cells` | [-1, 1] | 39.0 / 5.1<br>(—) | 44.4 / 14.0<br>(—) | 44.4 / 14.0<br>(—) | 44.4 / 14.0<br>(—) |
| | All (log-uniform) | 10.6 / 6.4<br>(—) | 20.6 / 9.8<br>(—) | 20.6 / 9.8<br>(—) | 20.6 / 9.8<br>(—) |
| `mathri_asinf_p1` | [-1, 1] | 42.0 / 7.7<br>(44.2 / 9.2) | 44.4 / 14.0<br>(100 / 10.2) | 44.4 / 14.0<br>(100 / 10.2) | 44.4 / 14.0<br>(100 / 10.2) |
| | All (log-uniform) | 11.0 / 5.7<br>(11.1 / 5.8) | 20.6 / 9.8<br>(25.8 / 7.7) | 20.6 / 9.8<br>(25.8 / 7.7) | 20.6 / 9.8<br>(25.8 / 7.7) |
| `mathri_asinf_p1_x4` | [-1, 1] | 44.5 / 2.5<br>(48.1 / 2.9) | 61.0 / 7.6<br>(125 / 9.7) | 61.0 / 7.7<br>(125 / 9.7) | 60.7 / 7.7<br>(125 / 9.7) |
| | All (log-uniform) | 29.4 / 3.8<br>(29.9 / 3.9) | 44.4 / 5.8<br>(67.9 / 8.2) | 44.5 / 5.8<br>(68.0 / 8.2) | 44.5 / 5.8<br>(68.0 / 8.2) |
| `mathri_asinf_p1_x8` | [-1, 1] | 67.9 / 2.8<br>(73.2 / 3.0) | 109 / 8.5<br>(167 / 9.8) | 109 / 8.6<br>(168 / 9.8) | 109 / 8.4<br>(167 / 9.8) |
| | All (log-uniform) | 65.5 / 3.9<br>(64.5 / 3.8) | 102 / 7.6<br>(134 / 9.3) | 102 / 7.6<br>(134 / 9.4) | 102 / 7.6<br>(135 / 9.4) |
| `mathri_asinf_p1_x16` | [-1, 1] | 73.9 / 2.8<br>(81.6 / 3.1) | 157 / 8.1<br>(199 / 9.2) | 157 / 8.1<br>(199 / 9.2) | 157 / 8.1<br>(199 / 9.2) |
| | All (log-uniform) | 73.0 / 2.9<br>(78.6 / 3.1) | 142 / 7.6<br>(189 / 9.1) | 142 / 7.6<br>(190 / 9.1) | 142 / 7.6<br>(190 / 9.1) |
| `mathri_asinf_p3` | [-1, 1] | 33.9 / 5.1<br>(—) | 44.3 / 14.0<br>(—) | 44.4 / 14.0<br>(—) | 44.4 / 14.0<br>(—) |
| | All (log-uniform) | 10.1 / 6.4<br>(—) | 20.6 / 9.8<br>(—) | 20.6 / 9.8<br>(—) | 20.6 / 9.8<br>(—) |
| `mathri_asinf_p6` | [-1, 1] | 41.8 / 6.0<br>(44.0 / 7.4) | 44.4 / 14.0<br>(100 / 10.2) | 44.4 / 14.0<br>(100 / 10.2) | 44.4 / 14.0<br>(100 / 10.2) |
| | All (log-uniform) | 10.8 / 5.7<br>(11.1 / 5.7) | 20.6 / 9.8<br>(25.8 / 7.7) | 20.6 / 9.8<br>(25.8 / 7.7) | 20.6 / 9.8<br>(25.8 / 7.7) |
| `mathri_asinf_p6_x4` | [-1, 1] | 44.5 / 2.2<br>(46.8 / 2.5) | 60.9 / 7.7<br>(125 / 9.7) | 60.9 / 7.7<br>(125 / 9.7) | 60.7 / 7.6<br>(125 / 9.7) |
| | All (log-uniform) | 29.5 / 3.8<br>(30.3 / 3.8) | 44.4 / 5.9<br>(68.0 / 8.2) | 44.4 / 5.8<br>(67.9 / 8.2) | 44.5 / 5.8<br>(68.2 / 8.2) |
| `mathri_asinf_p6_x8` | [-1, 1] | 67.8 / 2.3<br>(70.4 / 2.6) | 109 / 8.5<br>(169 / 9.8) | 109 / 8.6<br>(166 / 9.9) | 109 / 8.6<br>(168 / 9.8) |
| | All (log-uniform) | 64.2 / 3.5<br>(65.4 / 3.6) | 101 / 7.5<br>(135 / 9.3) | 102 / 7.5<br>(135 / 9.3) | 102 / 7.5<br>(135 / 9.3) |
| `mathri_asinf_p6_x16` | [-1, 1] | 69.6 / 2.3<br>(73.5 / 2.6) | 157 / 8.0<br>(199 / 9.2) | 157 / 8.0<br>(199 / 9.2) | 157 / 8.1<br>(199 / 9.2) |
| | All (log-uniform) | 70.1 / 2.6<br>(72.9 / 2.8) | 142 / 7.6<br>(190 / 9.1) | 142 / 7.6<br>(190 / 9.1) | 142 / 7.6<br>(190 / 9.1) |
| `mathri_asinf_in` | [-1, 1] | 60.1 / 9.5<br>(120 / 19.8) | 146 / 145<br>(201 / 199) | 146 / 145<br>(201 / 199) | 146 / 145<br>(201 / 199) |
| | All (log-uniform) | 25.4 / 7.7<br>(28.5 / 7.4) | 109 / 108<br>(111 / 112) | 109 / 108<br>(112 / 112) | 109 / 108<br>(113 / 112) |
| `mathri_asinf_in_x4` | [-1, 1] | 76.2 / 9.7<br>(132 / 16.8) | 178 / 45.8<br>(218 / 55.3) | 178 / 45.8<br>(217 / 55.4) | 176 / 45.6<br>(217 / 55.4) |
| | All (log-uniform) | 48.2 / 7.7<br>(67.0 / 8.3) | 137 / 34.6<br>(153 / 38.5) | 137 / 34.6<br>(153 / 38.4) | 137 / 34.6<br>(153 / 38.4) |
| `mathri_asinf_in_x8` | [-1, 1] | 118 / 10.0<br>(175 / 15.2) | 220 / 28.2<br>(259 / 31.8) | 219 / 28.1<br>(258 / 31.9) | 221 / 28.1<br>(258 / 31.9) |
| | All (log-uniform) | 106 / 8.8<br>(119 / 9.4) | 185 / 23.1<br>(200 / 24.4) | 186 / 23.2<br>(200 / 24.5) | 186 / 23.1<br>(200 / 24.5) |
| `mathri_asinf_in_x16` | [-1, 1] | 168 / 9.7<br>(256 / 14.3) | 285 / 17.8<br>(365 / 22.6) | 285 / 17.7<br>(366 / 22.6) | 285 / 17.7<br>(368 / 22.8) |
| | All (log-uniform) | 190 / 10.5<br>(186 / 10.1) | 285 / 17.7<br>(294 / 18.1) | 284 / 17.7<br>(293 / 18.1) | 284 / 17.7<br>(295 / 17.9) |
| Apple `acosf` | [-1, 1] | 47.2 / 24.9 | 47.1 / 25.0 | 47.2 / 25.0 | 47.2 / 25.0 |
| | All (log-uniform) | 17.4 / 6.0 | 17.4 / 6.0 | 17.4 / 6.1 | 17.4 / 6.0 |
| glibc `acosf` | [-1, 1] | 68.9 / 26.5 | 69.1 / 26.2 | 69.3 / 26.3 | 69.2 / 26.0 |
| | All (log-uniform) | 14.2 / 11.3 | 13.6 / 10.8 | 13.9 / 11.3 | 13.6 / 10.8 |
| musl `acosf` | [-1, 1] | 66.8 / 25.7 | 66.9 / 25.5 | 66.7 / 25.7 | 66.8 / 25.6 |
| | All (log-uniform) | 12.1 / 9.5 | 12.3 / 9.5 | 12.4 / 9.5 | 12.4 / 9.5 |
| LLVM-libc `acosf` | [-1, 1] | 57.9 / 26.1 | 57.2 / 25.1 | 57.4 / 25.1 | 57.4 / 25.2 |
| | All (log-uniform) | 24.6 / 10.0 | 24.8 / 9.8 | 24.8 / 9.9 | 24.8 / 9.8 |
| CORE-MATH `acosf` | [-1, 1] | 41.6 / 16.9 | 41.6 / 16.9 | 41.7 / 16.8 | 41.6 / 16.9 |
| | All (log-uniform) | 32.1 / 21.3 | 31.9 / 21.4 | 31.9 / 21.4 | 31.9 / 21.4 |
| `mathri_acosf_cr` | [-1, 1] | 44.7 / 8.5<br>(100 / 10.8) | 44.3 / 11.1<br>(100 / 10.8) | 44.3 / 11.1<br>(100 / 10.8) | 44.4 / 11.1<br>(100 / 10.8) |
| | All (log-uniform) | 46.7 / 12.9<br>(82.5 / 12.2) | 44.3 / 11.1<br>(82.4 / 12.2) | 44.3 / 11.1<br>(82.5 / 12.2) | 44.3 / 11.1<br>(82.4 / 12.2) |
| `mathri_acosf_cr_x4` | [-1, 1] | 62.6 / 7.5<br>(125 / 9.8) | 62.2 / 7.5<br>(125 / 9.8) | 62.1 / 7.5<br>(125 / 9.8) | 62.0 / 7.5<br>(125 / 9.8) |
| | All (log-uniform) | 62.7 / 7.5<br>(125 / 9.8) | 61.6 / 7.5<br>(125 / 9.8) | 62.2 / 7.5<br>(125 / 9.8) | 61.9 / 7.5<br>(125 / 9.8) |
| `mathri_acosf_cr_x8` | [-1, 1] | 96.2 / 7.6<br>(151 / 9.2) | 94.0 / 7.7<br>(151 / 9.2) | 94.7 / 7.5<br>(151 / 9.2) | 93.8 / 7.8<br>(151 / 9.2) |
| | All (log-uniform) | 94.7 / 7.6<br>(151 / 9.3) | 94.2 / 7.8<br>(151 / 9.3) | 93.5 / 7.7<br>(151 / 9.2) | 94.5 / 7.7<br>(151 / 9.2) |
| `mathri_acosf_cr_x16` | [-1, 1] | 137 / 7.5<br>(176 / 8.7) | 136 / 7.3<br>(176 / 8.8) | 136 / 7.3<br>(175 / 8.8) | 135 / 7.3<br>(176 / 8.7) |
| | All (log-uniform) | 136 / 7.4<br>(175 / 8.7) | 136 / 7.3<br>(176 / 8.8) | 136 / 7.4<br>(176 / 8.8) | 136 / 7.3<br>(176 / 8.8) |
| `mathri_acosf_p0` | [-1, 1] | 48.8 / 8.8<br>(53.4 / 11.0) | 44.5 / 13.0<br>(100 / 11.2) | 44.5 / 13.0<br>(100 / 11.2) | 44.4 / 13.0<br>(100 / 11.2) |
| | All (log-uniform) | 48.8 / 8.8<br>(53.4 / 10.9) | 44.5 / 13.0<br>(82.5 / 13.2) | 44.5 / 13.0<br>(82.5 / 13.1) | 44.5 / 13.0<br>(82.5 / 13.2) |
| `mathri_acosf_p0_x4` | [-1, 1] | 55.0 / 4.5<br>(59.9 / 5.6) | 61.9 / 7.5<br>(123 / 9.8) | 61.9 / 7.5<br>(123 / 9.8) | 61.8 / 7.6<br>(123 / 9.8) |
| | All (log-uniform) | 55.0 / 4.5<br>(59.8 / 5.6) | 61.9 / 7.5<br>(123 / 9.8) | 61.9 / 7.5<br>(123 / 9.8) | 61.8 / 7.5<br>(123 / 9.8) |
| `mathri_acosf_p0_x8` | [-1, 1] | 79.4 / 4.7<br>(95.0 / 5.9) | 109 / 8.2<br>(165 / 9.8) | 109 / 8.4<br>(165 / 9.8) | 110 / 8.3<br>(165 / 9.8) |
| | All (log-uniform) | 78.8 / 4.6<br>(93.8 / 5.9) | 109 / 8.4<br>(165 / 9.8) | 109 / 8.1<br>(165 / 9.8) | 110 / 8.4<br>(165 / 9.8) |
| `mathri_acosf_p0_x16` | [-1, 1] | 105 / 4.8<br>(124 / 5.9) | 152 / 7.8<br>(189 / 8.9) | 152 / 8.0<br>(189 / 8.9) | 152 / 7.9<br>(189 / 8.9) |
| | All (log-uniform) | 105 / 4.8<br>(124 / 5.9) | 152 / 8.1<br>(191 / 8.9) | 151 / 7.8<br>(190 / 8.9) | 151 / 8.0<br>(191 / 8.9) |
| `mathri_acosf_p0_cells` | [-1, 1] | 40.9 / 6.1<br>(—) | 44.5 / 13.0<br>(—) | 44.5 / 13.0<br>(—) | 44.5 / 13.0<br>(—) |
| | All (log-uniform) | 11.6 / 9.4<br>(—) | 44.5 / 13.0<br>(—) | 44.5 / 13.0<br>(—) | 44.4 / 13.0<br>(—) |
| `mathri_acosf_p1` | [-1, 1] | 42.3 / 8.9<br>(44.1 / 10.8) | 44.5 / 13.0<br>(100 / 11.2) | 44.5 / 13.0<br>(100 / 11.2) | 44.5 / 13.0<br>(100 / 11.2) |
| | All (log-uniform) | 11.7 / 9.4<br>(11.8 / 9.4) | 44.5 / 13.0<br>(82.6 / 13.1) | 44.5 / 13.0<br>(82.6 / 13.2) | 44.5 / 13.0<br>(82.6 / 13.1) |
| `mathri_acosf_p1_x4` | [-1, 1] | 42.8 / 2.8<br>(45.1 / 3.1) | 63.8 / 7.6<br>(126 / 9.9) | 63.7 / 7.6<br>(126 / 10.0) | 63.8 / 7.6<br>(126 / 9.9) |
| | All (log-uniform) | 41.2 / 5.0<br>(42.6 / 5.0) | 64.0 / 7.5<br>(126 / 10.0) | 63.8 / 7.6<br>(126 / 10.0) | 63.9 / 7.6<br>(126 / 10.0) |
| `mathri_acosf_p1_x8` | [-1, 1] | 72.8 / 3.0<br>(73.3 / 3.4) | 108 / 8.4<br>(165 / 9.7) | 108 / 8.4<br>(164 / 9.7) | 108 / 8.4<br>(165 / 9.7) |
| | All (log-uniform) | 67.9 / 3.6<br>(70.3 / 3.6) | 109 / 8.4<br>(165 / 9.7) | 108 / 8.3<br>(165 / 9.7) | 109 / 8.3<br>(165 / 9.7) |
| `mathri_acosf_p1_x16` | [-1, 1] | 74.3 / 3.0<br>(83.1 / 3.2) | 152 / 8.0<br>(189 / 8.9) | 152 / 8.1<br>(189 / 8.9) | 152 / 8.0<br>(190 / 8.9) |
| | All (log-uniform) | 74.7 / 3.0<br>(82.6 / 3.3) | 152 / 8.1<br>(190 / 8.9) | 152 / 8.0<br>(191 / 8.9) | 151 / 8.0<br>(191 / 8.9) |
| `mathri_acosf_p6` | [-1, 1] | 33.8 / 5.1<br>(44.2 / 9.0) | 44.5 / 13.0<br>(100 / 11.2) | 44.5 / 13.0<br>(100 / 11.2) | 44.5 / 13.0<br>(100 / 11.2) |
| | All (log-uniform) | 11.2 / 9.3<br>(11.7 / 9.3) | 44.5 / 13.0<br>(82.5 / 13.2) | 44.4 / 13.0<br>(82.6 / 13.2) | 44.5 / 13.0<br>(82.5 / 13.2) |
| `mathri_acosf_p6_x4` | [-1, 1] | 58.0 / 3.6<br>(44.6 / 2.6) | 61.9 / 7.5<br>(127 / 10.0) | 61.8 / 7.5<br>(126 / 9.9) | 61.8 / 7.5<br>(126 / 10.0) |
| | All (log-uniform) | 54.8 / 6.1<br>(42.6 / 4.9) | 61.9 / 7.5<br>(126 / 10.0) | 61.9 / 7.5<br>(126 / 10.0) | 61.9 / 7.5<br>(126 / 10.0) |
| `mathri_acosf_p6_x8` | [-1, 1] | 88.4 / 3.9<br>(71.7 / 2.9) | 108 / 8.0<br>(166 / 9.8) | 108 / 8.2<br>(167 / 9.8) | 109 / 8.1<br>(166 / 9.8) |
| | All (log-uniform) | 87.9 / 4.4<br>(69.7 / 3.1) | 108 / 8.2<br>(165 / 9.7) | 108 / 8.1<br>(165 / 9.7) | 108 / 8.2<br>(165 / 9.7) |
| `mathri_acosf_p6_x16` | [-1, 1] | 104 / 4.6<br>(74.2 / 2.8) | 152 / 8.0<br>(189 / 8.9) | 153 / 7.8<br>(189 / 8.9) | 152 / 7.8<br>(189 / 8.9) |
| | All (log-uniform) | 109 / 4.8<br>(73.8 / 2.8) | 152 / 7.9<br>(191 / 9.0) | 152 / 7.8<br>(191 / 8.9) | 152 / 7.8<br>(191 / 8.9) |
| `mathri_acosf_in` | [-1, 1] | 59.3 / 9.8<br>(117 / 27.7) | 146 / 145<br>(199 / 196) | 146 / 145<br>(199 / 196) | 146 / 145<br>(199 / 196) |
| | All (log-uniform) | 43.2 / 7.5<br>(114 / 22.4) | 132 / 130<br>(197 / 194) | 131 / 130<br>(197 / 194) | 133 / 130<br>(197 / 194) |
| `mathri_acosf_in_x4` | [-1, 1] | 77.0 / 9.9<br>(130 / 16.5) | 178 / 45.6<br>(218 / 55.9) | 178 / 45.7<br>(218 / 55.9) | 176 / 45.5<br>(218 / 55.8) |
| | All (log-uniform) | 53.2 / 6.7<br>(127 / 12.0) | 155 / 39.4<br>(216 / 54.9) | 155 / 39.5<br>(216 / 54.9) | 155 / 39.5<br>(216 / 54.9) |
| `mathri_acosf_in_x8` | [-1, 1] | 118 / 10.1<br>(173 / 15.0) | 216 / 27.8<br>(254 / 31.3) | 217 / 27.8<br>(254 / 31.3) | 216 / 27.8<br>(254 / 31.3) |
| | All (log-uniform) | 96.7 / 8.0<br>(159 / 10.8) | 191 / 24.4<br>(240 / 30.5) | 191 / 24.2<br>(241 / 30.4) | 191 / 24.3<br>(241 / 30.5) |
| `mathri_acosf_in_x16` | [-1, 1] | 172 / 9.8<br>(251 / 14.3) | 286 / 17.8<br>(358 / 22.2) | 286 / 17.8<br>(358 / 22.1) | 286 / 17.8<br>(358 / 22.1) |
| | All (log-uniform) | 168 / 9.4<br>(196 / 10.7) | 271 / 16.9<br>(299 / 18.3) | 272 / 17.0<br>(298 / 18.2) | 273 / 16.9<br>(297 / 18.3) |

The latency of the programs on the arctangent core is mostly the two binary64 divisions in series (the quotient, then `h`), with the square root before them for `asinf` and `acosf`. `mathri_asinf_p0` and `mathri_acosf_p0` avoid both divisions (see [below](#asinf-and-acosf-p0)).

`mathri_atanf_cr`, `mathri_asinf_cr` and `mathri_acosf_cr` are the one-polynomial programs of [Correct rounding](#correct-rounding). The previous programs were the kernels below with their hard cases as exceptions. In round-to-nearest they took 92.5 / 17.4, 122 / 26.2 and 97.1 / 25.3. In the directed modes they took 207–254 through the interval version.

The M4 rows of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)); the SPMD versions, the other rounding modes and the build without FMA still run the former one. Both were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `atanf` | 22.4 / 5.8 | 38.4 / 7.3 | 32.6 / 9.4 |
| `asinf` | 25.2 / 5.6 | 30.0 / 10.2 | 27.8 / 9.8 |
| `acosf` | 25.6 / 5.8 | 29.9 / 10.1 | 29.3 / 10.0 |

The scalar programs beside the ones they replace, on a shared x86 virtual machine (time-stamp counter ticks, not core cycles; Clang 18, `-O3 -march=native`; all of them in one interleaved run, the minimum of 40 rounds), in round-to-nearest, latency / throughput:

| Function | `_cr` | `_p0`, before | `_p0` | lower tiers, before | lower tier | `_in`, before | `_in` |
|---|---|---|---|---|---|---|---|
| `atanf` | 33.6 / 8.2 | 61.8 / 15.4 | 32.0 / 5.8 | 31.8 / 6.1 (`_p13`) | 27.7 / 4.4 (`_p6`) | 70.1 / 17.7 | — |
| `asinf` | 36.9 / 8.1 | 46.9 / 8.8 | 31.7 / 5.2 | 33.9 / 6.5 (`_p6`) | 28.6 / 4.4 (`_p3`) | 106 / 36.2 | 46.9 / 14.5 |
| `acosf` | 37.5 / 8.2 | 46.0 / 10.1 | 33.0 / 6.8 | 34.6 / 9.3 (`_p1`) | 27.9 / 4.0 (`_p6`) | 105 / 37.1 | 48.1 / 14.9 |

## Programs

The three functions share one core, `K(q) ≈ arctan q` on `q ∈ [0, 1]` in binary64 (`Mathri/Atan/F32/Kernel.lean`), and round once to binary32 (`Mathri/Atan/F32/Fn.lean`):

    i = round(64·q)                  by adding and subtracting 1.5·2^52
    t = i/64                         exact
    h = (q - t) / (1 + q·t)          q - t exact; |h| ≤ 1/128
    y = h + (h·S)·(C1 + S·(C2 + S·C3)),  S = h·h
    K = T[i] + y                     T[i] = RN(arctan(i/64))

`arctan q = arctan t + arctan h`. The coefficients are the binary64 values nearest to `-1/3`, `1/5` and `-1/7` (the Taylor series, whose remainder is below `2^-60·|h|` there), and every table entry is checked by the kernel against FloatLib's enclosure of `arctan` (`Mathri/Atan/F32/Table.lean`, `Data.lean`, generated by `tools/synth_atanf.py`). `K` is within `7·2^-53·arctan q` of `arctan q` (`atK_spec` in `Mathri/Atan/F32/Core.lean`; the real-number part is `atK_real` in `Err.lean`). Below `q = 1/128`, `i = 0` and `K = y`.

The wrappers bring every input to such a `q`, as `atan2` does in the first octant, with `a = |x|`:

| | condition | value |
|---|---|---|
| `atanf` | `a ≤ 1` | `K(a)` |
| | `a > 1` | `π/2 - K(1/a)` |
| `asinf` | `a < 1/√2` | `K(a/s)`, `s = √(1 - a·a)` |
| | `a > 1/√2` | `π/2 - K(s/a)` |
| `acosf`, `x ≥ 0` | `a < 1/√2` | `π/2 - K(a/s)` |
| | `a > 1/√2` | `K(s/a)` |
| `acosf`, `x < 0` | `a < 1/√2` | `π/2 + K(a/s)` |
| | `a > 1/√2` | `π - K(s/a)` |

`atanf` and `asinf` are odd: they flip the sign of the result for a negative `x`. The tests against `1` and `1/√2` are on the word of `a` (`0x3f3504f3` is the binary32 below `1/√2`), so the quotient is below `1` with room to spare. `a·a` is exact for a binary32 `a`, and so is `1 - a·a` above `1/√2`; the square root is the IEEE operation, a new MathriIR node (`sqrt64`), printed as an SSE2 or AArch64 instruction so that the C depends neither on libm nor on `errno`. `π/2` and `π` are their binary64 roundings, within `2^-54` relatively.

With the quotient within `2.9·2^-53` relatively, every kernel is within `12·2^-53·|F|` of its function `F` (`atanKer_spec` in `AtanKer.lean`, `asinKer_spec` and `acosKer_spec` in `AsinKer.lean`; the outer error is `at_out_real` in `OutErr.lean`). The worst case is `π/2 - K(s/a)`, about `11.9·2^-53`. That is far below half an ulp, so the programs are faithful with no axiom (`Mathri/Atan/F32/Spec.lean`); over all 2<sup>32</sup> words their largest error is 0.5000 ulp. NaN gives NaN, `atanf(±∞) = ±RN(π/2)`, `asinf` and `acosf` give NaN outside `[-1, 1]`, and `atanf` and `asinf` return `±0` as they are.

These programs use no FMA. `mathri_<f>_cr` is such a program, so it is its own FMA-free program and gives the same bits on every target. `mathri_atanf_p0` runs it with a core with FMA and another last rounding ([below](#directed-rounding-modes)); `mathri_atanf_p0_any` runs it with this core, without FMA, for the FMA-free programs of [Without FMA](#without-fma) outside round-to-nearest.

### `asinf` and `acosf` p0

`mathri_asinf_p0` and `mathri_acosf_p0` run another kernel, with no division, as the binary64 [`asin`](atan.md) does (`Mathri/Atan/F32/P0/`). With `a = |x|`:

    a < 1/2:   w = RN(a·a),          u = a
    a ≥ 1/2:   w = (1 - a)·0.5,      exact,  u = RN(√w)
    t = fma(u·w, P(w), u) ≈ arcsin u

and `arcsin a = π/2 - 2·arcsin √w` above 1/2. `asinf` returns `t` below 1/2 and `fma(t, -2, π/2)` above; `acosf` returns `fma(t, k, c)` with `(k, c) = (∓1, π/2)` below 1/2, `(2, 0)` for `x ≥ 1/2` and `(-2, π)` for `x ≤ -1/2`. Both arms are computed and selected, so the kernels have no branch. `P` has degree 6 in `w` (`arcsin z ≈ z + z³·P(z²)` on `[0, 1/2]` within `1.01·2^-30·z`), is evaluated by Estrin's scheme, and comes from a Remez fit by [`tools/synth_asinf_p0.py`](../tools/synth_asinf_p0.py). The kernel checks the fit, on its derivative `1/√(1 - v)`, on boxes (`SqCert.lean`, `SqApprox.lean`). The kernels are within `2^-26` of `arcsin a` and `arccos x`, relatively (`sfAsinK_spec`, `sfAcosK_spec` in `SqKer.lean`). At `|x| = 1` they are evaluated: `π/2`, `0` and `π`.

The result is rounded by the hardware's conversion, which is faithful in round-to-nearest (`asinfFnR_faithful`, `acosfFnR_faithful` in `Mathri/Atan/F32/P0/Fn.lean`). Outside round-to-nearest the two programs return `mathri_asinf_cr` and `mathri_acosf_cr`, which round correctly in every mode and so are faithful in every mode, with no mode switch (`MATHRI_RM_ALT`; theorems `Mathri.Atan.F32.CrAlt.asinf_p0_any` and `acosf_p0_any`, from `IsRound.err_ulp` in `Mathri/F32/RoundUlp.lean`: a rounding in any direction is within one ulp). With FMA that is the square-root kernel, 2.4 times as fast as the programs on the arctangent core described [below](#directed-rounding-modes) that they ran before (`mathri_asinf_p0_any`, `mathri_acosf_p0_any`, kept as programs). These fallbacks rest on the cell axioms of the `cr` programs, `Mathri.TMD.asinf_cell` and `acosf_cell` (the theorems `Mathri.Atan.F32.CrAlt.asinfSq_any`, `acosfSq_any` with FMA, `asinfNf_any`, `acosfNf_any` without, from `SqAsinGen.spec`, `SqAcosGen.spec`, `AsinGen.spec`, `AcosGen.spec`), which `MathriTMD` proves (`Mathri.TMD.asinf_cell_proved`, `acosf_cell_proved`; the axiom-free versions of the four specs are `asinf_cr`, `acosf_cr`, `asinf_cr_fma` and `acosf_cr_fma` in `MathriTMD.lean`). So `mathri_asinf_p0`, `_p1`, `_p6` and `mathri_acosf_p0`, `_p1` keep their promise in round-to-nearest with no axiom, and in the other modes under those two axioms, both proved. The kernels use FMA: without it, `mathri_asinf_p0` and `mathri_acosf_p0` run the same kernels with multiplications and additions ([Without FMA](#without-fma)).

### p1

`mathri_atanf_p1`, `mathri_asinf_p1` and `mathri_acosf_p1` are within 2 ulp and compute in binary32 with FMA (`Mathri/Atan/F32/P1/`). The three share one tail on a reduced `u` and `w`:

    c = fma(k, u, C),   d = fma(u·(k·w), P, D),   r = c + d

with `|r|` and, for the odd functions, the sign of `x` put back. With `a = |x|`:

| | condition | `u` | `w` | `P` | `(k, C + D)` |
|---|---|---|---|---|---|
| `asinf` | `a < 1/2` | `a` | `a·a` | `A(w)` | `(1, 0)` |
| | `a ≥ 1/2` | `RN(√w)` | `(1 - a)·0.5`, exact | `A(w)` | `(-2, π/2)` |
| `acosf`, `x ≥ 0` | `a < 1/2` | `a` | `a·a` | `A(w)` | `(-1, π/2)` |
| | `a ≥ 1/2` | `RN(√w)` | `(1 - a)·0.5` | `A(w)` | `(2, 0)` |
| `acosf`, `x < 0` | `a < 1/2` | `a` | `a·a` | `A(w)` | `(1, π/2)` |
| | `a ≥ 1/2` | `RN(√w)` | `(1 - a)·0.5` | `A(w)` | `(-2, π)` |
| `atanf` | `a ≤ 1` | `a` | `q·q` | `Q(fma(q, q, -S0))` | `(1, 0)` |
| | `a > 1` | `q = RN(1/a)` | `q·q` | `Q(fma(q, q, -S0))` | `(-1, π/2)` |

`C + D` is `π/2` or `π` as two binary32 (`asinf` above 1/2 splits it as `C = 0x1.821fb6p+0`, `D = 0x1.ffffe8p-5`). `arcsin z ≈ z + z³·A(z²)` on `[0, 1/2]` within `2^-27·z` (`A` of degree 5, Estrin's scheme); `arctan q ≈ q + q³·Q(q² - S0)` on `[0, 1]` within `2^-28·q` (`Q` of degree 10, `S0 = 0x1.fe8p-2` centers the argument); both are fitted by [`tools/synth_atanf_p1.py`](../tools/synth_atanf_p1.py) and checked by the kernel on their derivatives (`Cert.lean`, `Approx.lean`). The arms are selected, not branched, except the division of `atanf`.

The roundings are bounded by a small analyzer run in the kernel (`Ana.lean`): every node of a branch carries an interval of its ideal value, a bound of its error and, where it applies, the power of two its result is a multiple of, so that exact roundings (`w`, products by `k`) cost nothing. `tools/synth_atanf_p1.py` cuts each branch's inputs into pieces (70 in all, `PcsA.lean`, `PcsB.lean`, `PcsC.lean`) on which the final sum `c + d` is within 2 ulp of any real within the polynomial's error, the rounding of `√w` or `1/a` and of the constants (`Kind.A` in `Br.lean`) of the ideal sum; the pieces above 1/2 are runs of the 2<sup>-24</sup> grid of `a` and give bounds of the computed `u`. `Spec.lean` and `AtanSpec.lean` turn the functions into these sums (`arcsin a = π/2 - 2·arcsin √w`, `arccos x = π/2 - arcsin x`, `arctan a = π/2 - arctan(1/a)`; `acosf(1) = 0` is evaluated). Below 2<sup>-12</sup> `atanf` and `asinf` return `x`; `acosf` returns `RN(π/2)` below 2<sup>-26</sup> and `atanf` returns `±RN(π/2)` from 2<sup>24</sup> on, where the kernels' products would underflow. The underflow flag is still raised, where `_p0` and `_cr` raise only inexact, by `acosf` for 2<sup>-26</sup> ≤ |x| < 2<sup>-15.75</sup> (`w⁴` in Estrin's scheme) and by `atanf` where `q²` is within 2<sup>-15.75</sup> of `S0` (about two thousand inputs); flags are not part of the promise. Over all 2<sup>32</sup> words the results are at most one binary32 step from `mathri_<f>_cr` (1.27, 1.15 and 1.25 ulp at most against the double-precision libm).

The three are proved in round-to-nearest only (`Mathri.Atan.F32.P1.Inst`); in the other modes they run `mathri_asinf_cr`, `mathri_acosf_cr` and `mathri_atanf_p0` (`MATHRI_RM_ALT`, `Mathri.Atan.F32.CrAlt.asinf_p1_any`, `acosf_p1_any`, `Mathri.Registry.atanf_p1_any`). They need FMA; without it the names `_p1` run the `p0` programs.

### p6, p4 and p13

`mathri_asinf_p6` (within 2<sup>6</sup> ulp), `mathri_atanf_p4` (2<sup>4</sup>) and `mathri_atanf_p13` (2<sup>13</sup>) are the `p1` programs with shorter polynomials (`Mathri/Atan/F32/P6/`, `P4/`, `P13/`, generated by [`tools/synth_atanf_pn.py`](../tools/synth_atanf_pn.py)):

| | polynomial | scheme |
|---|---|---|
| `asinf_p6` | `A` of degree 2 in `w` | Horner |
| `atanf_p4` | `Q` of degree 5 in `s = q·q` | Estrin |
| `atanf_p13` | `Q` of degree 2 in `s` | Horner |

`atanf` drops the centering `S0`: the polynomial is in `q·q` directly. The coefficients are fitted with relative weight and rounded to binary32 one at a time. The proofs reuse those of `p1` (`Mathri/Atan/F32/Pn/`, the tier generic in its polynomial and its bound `2^N`): the kernel checks, on boxes (`Cert.lean`), that the new polynomial is within `E1` of `p1`'s (`2^-19.1`, `2^-20.4` and `2^-11.8`), so the approximation is within `2^-27 + E1` or `2^-28 + E1` relatively (`Approx.lean`), and the same analyzer, with the bound `2^N` in place of 2 ulp, checks each branch on pieces (`Pcs*.lean`). The cut-offs, special values and modes are those of `p1`: outside round-to-nearest they run `mathri_asinf_cr` and `mathri_atanf_p0`. `atanf_p4` raises the underflow flag above |x| = 2<sup>15.75</sup> (`s⁴` in Estrin's scheme), where `_p1` does not.

Over all 2<sup>32</sup> words in round-to-nearest, the largest errors are 30.4 ulp (`asinf_p6`), 11.9 ulp (`atanf_p4`) and 3852 ulp (`atanf_p13`) against the double-precision libm.

The same shorter polynomial gives an `acosf_p6` (28.7 ulp), which the generated modules still prove (`acosf_p6` in `Mathri.Atan.F32.P6.Inst`) but which is not in the ladder: it was measured under 10% faster than `acosf_p1` except at `x8`.

### Cells of x²

With FMA, the scalar names `mathri_atanf_pN`, `asinf_pN` and `acosf_pN` run the kernel of the binary64 [cells of x²](atan.md#cells-of-x) in binary32 arithmetic (`Mathri/Atan/F32/Geo/`), with no division and no square root:

    u = fma(x, x, 1)                 (asinf, acosf: fma(-x, x, 1 - 2^-24))
    j = (word(u) >> 19) & 127        16 cells for each binade of u; & 255 for atanf
    w, c0, c1, c2 = T[j],  c3 = U[j]                        (atanf: c3, c4)
    t = fma(x, x, -w),  q = fma(t·t, c3, fma(t, c2, c1))    atanf: fma(t, c4, c3) for c3; below p0: fma(t, c2, c1)
    atanf, asinf:  fma(x, c0, (x·t)·q)
    acosf_p0:      p = x·c0,  s = C - p,  s + fma(-(x·t), q, (((C - s) - p) - fma(x, c0, -p)) + Cl)
    acosf_p6:      fma(-x, fma(t, q, c0), C)

`w` is a binary32 near the middle of the cell for which `S(w)` is the binary32 `c0` up to about 2<sup>-36</sup>. The range is `2^-12 ≤ |x| < 255` for `atanf` and `|x| < 0x1.feep-1` for the others, from 2<sup>-12</sup> for `asinf` and 2<sup>-26</sup> for `acosf`. Below it the result is `x`, or `RN(π/2)` for `acosf`. From 255 on `atanf` is `C + (Cl - 1/|x|)` with the sign of `x` (`Mathri/Atan/F32/Geo/Big.lean`), and near 1 `asinf` and `acosf` call the former `p0`, which needs no axiom, as a cold function. A table takes 2.5 KB for `p0` and 2 KB below it, 6 and 4 KB for `atanf`; `acosf` uses those of `asinf`.

The rows come from [`tools/gen_atan_geo.py`](../tools/gen_atan_geo.py). The kernel compares each with the certified polynomial of its cell, and bounds the roundings of `q` by the analyzer of [`p1`](#p1) and those of the products with `x` relatively to `|x|` (`mq_err`; `rowOK`, `rowOKc`, `rowOKl` in `Check.lean` and `Acos.lean`, four rows for each kernel check). Theorems `atan_spec`, `asin_spec`, `acos_spec` and `acosLow_spec`, with no axiom.

| Program | Error proved | Largest over all 2<sup>32</sup> words |
|---|---|---|
| `mathri_atanf_p0_cells`, `asinf_p0_cells`, `acosf_p0_cells` | faithful | 0.671, 0.547, 0.575 ulp |
| `mathri_asinf_p3` | 2<sup>3</sup> ulp | 3.54 ulp |
| `mathri_atanf_p6`, `acosf_p6` | 2<sup>6</sup> ulp | 29.1, 19.1 ulp (every second word) |

The names `_p0_cells` tell the programs from `mathri_atanf_p0`, `asinf_p0` and `acosf_p0`, which stay as the SPMD programs (of `asinf` and `acosf`) and the slow paths. The SPMD versions keep the programs without tables: `cr` for `atanf_p0`, and `p1`, `p4`, `p6` and `p13`. On x86 the cells were faster for `atanf_p0` on `|x| ≤ π/2`, but every lane off the range is a call of its own: on inputs log-uniform over the finite range `x4` took 21.5 against 5.2.

Outside round-to-nearest they run `mathri_asinf_cr`, `mathri_acosf_cr` or `mathri_atanf_p0_dir` (`Mathri/Atan/F32/Geo/Alt.lean`). The last is the program of `atanf_cr` that rounds in every mode, with the words of `±RN(π/2)` at `±∞` that the promise of `pN` asks for (`Mathri.Atan.F32.P0.DirInst.any`), so it rests on `Mathri.TMD.atanf_cell` as `atanf_cr` does.

### Without FMA

The FMA-free programs of round-to-nearest are their own programs, not the FMA programs with each FMA split (`Mathri/Atan/F32/NoFma/`, `Mathri/Atan/F32/P0/NoFma/`):

- `atanf` p0 and p13 (`Mathri.Atan.F32.P0.NoFma.atanf_p0`, `Mathri.Atan.F32.P13.NoFma.atanf_p13`) take `q = a` or `q = RN(1/a)` (both computed and selected), `t = q + (q·q²)·P(q²)` in binary64 multiplications and additions, `P` by Estrin's scheme, and `RN(π/2 - t)` above 1, with no table. `P` has degree 9 and 4. [`tools/synth_atanf_nf.py`](../tools/synth_atanf_nf.py) fits it on the derivative of `arctan`, `1/(1 + v)`, and the kernel checks that fit and the bound on `|P|` on boxes (`AtCert.lean`; `atN_approx` and `at_bound` in `Mathri/Atan/F32/NoFma/AtApprox.lean`). The script also writes the error chain of the evaluation (`AtPoly.lean`). The kernel is within `c·arctan a` of `arctan a`, with `c = 2^-26.15` and `2^-13.35` (`atNK_spec` in `AtKer.lean`). `Mathri.F32.NearLast.close` turns that into `2^p` ulp once rounded: it needs `1/2 + 2^25·c ≤ 2^p`.
- `asinf` p0 and `acosf` p0 (`Mathri.Atan.F32.P0.NoFma.asinf_p0`, `acosf_p0`) run the kernel of [above](#asinf-and-acosf-p0) with `t = u + (u·w)·P(w)` (`P` by Estrin's scheme without FMA, `NoFma/SqPoly.lean`) and `RN(t·k) + c` in place of `fma(t, k, c)`. `t·k` is exact for `k = ±1, ±2`, so the last step rounds once, as the FMA does. The proofs of `SqKer.lean` take the step and the last operation as parameters (`SfStepOK`, `SfLastOK`), so the FMA kernels and these share them (`nfAsinK_spec`, `nfAcosK_spec` in `NoFma/SqKer.lean`).
- `mathri_asinf_p1`, `_p6`, `mathri_acosf_p1` and `_p6` without FMA (`Mathri/Atan/F32/P1/NoFma/`, `P6/NoFma/`) are the programs of [`p1`](#p1) and [`p6`](#p6-p4-and-p13) entirely in binary32, with `(k·u + C) + (u·(k·w)·P(w) + D)` for the two FMAs and the last sum, and each FMA of `P` split (`P` of degree 5 by Estrin's scheme, and of degree 2 by Horner's). They are within 2 and 2<sup>6</sup> ulp. [`tools/synth_atanf_pn.py`](../tools/synth_atanf_pn.py) generates them as the other tiers: the checker of the error on each piece has a sum node (`Mathri.Atan.P1.addAb`), and a tier names its two last steps (`Mathri.Atan.Pn.Tier.cN`, `dN`). `acosf_p6` is in the FMA-free ladder only.

The `p0` and `p13` programs round to binary32 by the hardware's conversion, so they are proved in round-to-nearest only. In the other modes they run `mathri_atanf_p0_any`, `mathri_asinf_cr` and `mathri_acosf_cr` (the FMA-free ones), faithful in every mode and FMA-free (`MATHRI_RM_ALT`, listed in `Mathri.Registry.altModes32NoFma`; theorems `Mathri.Registry.atanf_p0_nf_any`, `atanf_p13_nf_any`, `Mathri.Atan.F32.CrAlt.asinf_p0_nf_any` and `acosf_p0_nf_any`). `atanf` cannot fall back on `atanf_cr` likewise: its promise fixes the words of `±RN(π/2)` at `±∞`, which `atanf_cr` rounds in the caller's mode. Outside round-to-nearest the `p1` and `p6` programs run `mathri_asinf_cr` and `mathri_acosf_cr` likewise (`Mathri.Atan.F32.CrAlt.asinf_p1_nf_any`, `asinf_p6_nf_any`, `acosf_p1_nf_any`, `acosf_p6_nf_any`). Without FMA, the names `p1` and `p4` of `atanf` run the `p0` programs. Over all 2<sup>32</sup> words, built without FMA, the largest errors of `atanf` p0 and p13 are 1 and 418 ulp (bounds 1 and 8192), and those of `asinf` and `acosf` p0 are 1 ulp each, as the test reports them.

On an AMD Ryzen 7 9700X (Windows, GCC 15.2, `-O2 -march=native`; the FMA-free builds with `-DMATHRI_NO_FMA`, checked to have no FMA instruction), in ns, latency / throughput, minimum of two alternating runs on a loaded machine. The columns are the FMA-free build before these programs, the FMA-free build with them, and the FMA build:

| Function | before | without FMA | with FMA |
|---|---|---|---|
| libm `atanf` | 47.2 / 39.4 | | |
| `mathri_atanf_cr` | 15.1 / 6.37 | 14.9 / 6.14 | 15.0 / 6.07 |
| `mathri_atanf_cr_x16` | 41.4 / 1.84 | 41.9 / 1.80 | 41.9 / 1.86 |
| `mathri_atanf_p0` | 21.3 / 6.77 | 15.8 / 5.85 | 20.5 / 7.03 |
| `mathri_atanf_p0_x16` | 40.9 / 1.85 | 24.3 / 0.70 | 37.8 / 1.76 |
| `mathri_atanf_p13` | — | 14.7 / 5.51 | |
| `mathri_atanf_p13_x16` | — | 21.8 / 0.55 | |
| libm `asinf` | 55.0 / 47.4 | | |
| `mathri_asinf_p0` | 27.2 / 10.5 | 16.4 / 6.49 | 16.2 / 6.33 |
| `mathri_asinf_p0_x16` | 52.1 / 2.46 | 23.4 / 0.65 | 24.2 / 0.54 |
| libm `acosf` | 50.8 / 41.9 | | |
| `mathri_acosf_p0` | 27.1 / 10.9 | 16.5 / 10.6 | 16.6 / 8.92 |
| `mathri_acosf_p0_x16` | 52.2 / 2.60 | 22.6 / 0.64 | 22.6 / 0.61 |

An `asinf` at p6 on the same kernel with `P` of degree 4 was within 0.58 ulp, but it saved about 12% of the x16 throughput and nothing in scalar code, so it has no program. Nor has `atanf` at p4 without FMA: with `P` of degree 7 (15.4 / 5.66, x16 22.9 / 0.62) it gained too little over p0.

## Correct rounding

`mathri_atanf_cr` is one binary64 program with no rounding-mode guard, correctly rounded in FloatLib's six rounding modes ([cellpoly.md](cellpoly.md)). Generated by `mathri-cellpoly atanf --deg 6 --sample 4000 --seed 1` ([`tools/cellpoly/src/funcs/atan.rs`](../tools/cellpoly/src/funcs/atan.rs)), stored as [`tools/cellpoly/generated/atanf.c`](../tools/cellpoly/generated/atanf.c), with `a = |x|`, all in the caller's mode:

    |x| < 2^-12:   (float)(x·(1 - 2^-26))           exact, strictly inside the cell of atan x
    ±∞:            (float)(±RN(π/2))                 inside the cell of π/2
    x listed:      (float)z, z in the cell of atan x   5 exceptions
    otherwise:     i = clamp(bits(a)/2^19 - 1935, 0, 193)
                   h = (a - c_i)/(1 + a·c_i)  (i < 193; a - c_i and a·c_i exact), h = -1/a  (i = 193)
                   y = T_i + (h + h·q),  q = h²·(c2 + h²·(c4 + h²·c6));  (float)(±y)

`c_0 = 0`, and `c_i = 2^e·(1 + (2j + 1)/32 + 2^-28)` for the binade `2^e`, `-6 ≤ e ≤ 5`, and the top four bits `j` of `a`: 29 significant bits, so that `a·c_i` and `a - c_i` are exact and `h ≠ 0`, with `|h| ≤ 1/64 + 2^-29`. `T_i = RN(atan c_i)`, `T_193 = RN(π/2)`. The polynomial approximates `atan(h)/h - 1` within `2^-56.6` on `|h| ≤ 1/63`. Three positive inputs (`0x3feefcfb`, `0x45cc6129`, `0x47b8d9fa`) are hard: the generator gives them exact rows, and the kernel's result lands in the cell (or on the binary32 at its end where the mode rounds there) in each mode. The five exceptions are their negatives and `±0x3d8d6b23`.

Checked against the reference table on all 2<sup>32</sup> words in round-to-nearest, down, up and toward zero (`tests/exhaustive_cellpoly.c`): 0 wrong in each mode.

### The axiom

`Mathri.TMD.atanf_cell` ([`Mathri/Atan/F32/CR/CellPoly/TMD.lean`](../Mathri/Atan/F32/CR/CellPoly/TMD.lean)): every binary32 `x ≥ 2^-12` has `arctan x ± 2^-50·arctan x` inside one cell of the 25-bit grid, but the 23 it lists with the cell of `arctan x`, as [`tools/tmd_atanf_cell.c`](../tools/tmd_atanf_cell.c) `atanf 1 50` decided with MPFR (82 minutes on this machine, shared). The negative inputs follow by oddness.


### The proof

`Mathri.Atan.F32.CR.CellPoly.Gen.spec (m : Mode) : AtanSpec32RM m (fn.runM m)` in every mode (`AtanSpec32RM` in `CellPoly/Spec.lean`: the rounding of `arctan x` in `m` on every finite nonzero input, `±0` to itself, NaN to NaN, `±∞` to the rounding of `±π/2`), and `Gen.cr : CertifiedAtanfCR` from it by `atanSpec32CR_of_RM` and the words of `±∞` in round-to-nearest; `#print axioms` gives Lean's three and `Mathri.TMD.atanf_cell`. The modules, under [`Mathri/Atan/F32/CR/CellPoly/`](../Mathri/Atan/F32/CR/CellPoly):

- `Fn`: the program as MathriIR (`acpIR`), its model `acpF` and `acpFn_runM`.
- `Eval`: the evaluation `T + (h + h·q)` in mode `m` within `(1 + 2^-8)·2^-52·|Q| + 1.01·2^-52·|h|` of `Q = T + h·(1 + P(h))` (no second term when `T = 0`).
- `RedReal`, `Red`, `RedSpec`: the reduction in mode `m`: `h` within `(2^-51 + 2^-100)·|hx|` of the exact `hx = (a - c)/(1 + a·c)` (exact below `2^-6`), `|hx| ≤ 1/64 + 2^-29`, `|hx| ≤ arctan(a)/15` from `2^-6` on, and `arctan a = atan c_i + arctan hx`.
- `Tab`: the table against the kernel's enclosures of `atan c_i` and `π/2` (`acpTOK`): within `(65/64)·2^-53` of them.
- `Poly`: `ACPPolyOK`, `|P(h) - (atan(h)/h - 1)|` within `2^-56` through the alternating series of degree 9 (`interval` in `Gen`), so `|h·(1 + P(h)) - arctan h| ≤ 2^-55·|h|`.
- `Err`, `Acc`: the kernel within `(1 + 2^-8)·2^-52·|Qx| + 3.1·2^-52·|hx|` of `Qx = T + hx·(1 + P(hx))`, and with the table and the polynomial within `2^-50·arctan a` of `arctan a` (about `1.8·2^-52`).
- `Near`: the checks of the listed inputs in `ℚ`: the kernel's error interval around `Qx` lies strictly in the listed cell (`acpNearOK`, skipping inputs that are hard or exceptions for both signs), the exceptions' binary64 values with their sign (`acpExcOK`), and the hard inputs' results evaluated in each mode (`acpHardOK`, `acpInCellM`, which also admits a binary32 lower end of the cell in the modes that round to it).
- `Tiny`: `0 < |x| < 2^-12`, where `x·(1 - 2^-26)` lies in the cell just below `|x|` with `arctan x` (`Mathri.Real.arctan_tiny`), and `±RN(π/2)` in the cell of `±π/2`.
- `Spec`: the signed cases from the axiom on `|x|` (`Mathri.F32.isRound_of_cell_signed`), the special inputs, and the round-to-nearest promise.
- `Gen` (written by [`tools/gen_atanf_cr.py`](../tools/gen_atanf_cr.py)): the coefficients, tables, exceptions and hard inputs, and the checks (`decide +kernel`, `float_decide` per mode, `interval`).

### `asinf` and `acosf`

The same kernel on a binary64 `t`, generated by `mathri-cellpoly asinf|acosf --deg 6 --sample 4000 --seed 1` (`Arcf` in `atan.rs`), stored as [`asinf.c`](../tools/cellpoly/generated/asinf.c) and [`acosf.c`](../tools/cellpoly/generated/acosf.c). With `a = |x|`, all in the caller's mode:

    s = √(1 - a·a)        (a·a exact)
    t = a/s  (asin),  t = s/a  (acos)
    i = clamp(bits64(t)/2^48 - 16271, 0, 193)          atanf's slots
    h = (t - c_i)/(1 + t·c_i)  (t - c_i exact), or -1/t
    asin: ±(T_i + (h + h·q));  acos: T_i + (h + h·q) for x > 0, Tn_i - (h + h·q) for x < 0,  Tn_i = RN(π - atan c_i)

from `asin x = atan(x/√(1 - x²))` and `acos x = atan(√(1 - x²)/x)`, `π - atan(√(1 - x²)/|x|)`. Specials: `asinf`: `|x| < 2^-12` gives `x·(1 + 2^-26)`, `±1` gives `±RN(π/2)`; `acosf`: `±0` gives `RN(π/2)`, `1` gives `+0`, `-1` gives `RN(π)`; outside `[-1, 1]` a NaN. `t` is not exact and depends on the mode (up to `2.5·2^-52` relative in the directed modes), so the generator's rows are the program's own in each mode, its hard factor is 8, and the axioms' margin is `2^-49`. `asinf`: 4 hard inputs (`±0x3de5fa1e`, `±0x3f2ab445`), 2 exceptions (`±0x3f083a1a`). `acosf`: 3 hard inputs, 2 exceptions (`0x328885a3`, `0x39826222`). The polynomials differ from atanf's in the last bits only.

Checked on all 2<sup>32</sup> words in round-to-nearest, down, up and toward zero (`tests/exhaustive_cellpoly.c`, NaN outside `[-1, 1]`): 0 wrong for both.

The axiom `Mathri.TMD.asinf_cell` (in the same `TMD.lean`, `tmd_atanf_cell asinf 1 49`, 6.5 minutes on 8 Colab cores) lists 12 inputs, and `Mathri.TMD.acosf_cell` (`acosf 1 49`, both signs, 68 minutes) lists 36. Under them, both programs are proved correctly rounded in every mode.

`Mathri.Atan.F32.CR.CellPoly.AsinGen.spec (m) : AsinSpec32RM m (fn.runM m)` (`AsinSpec.lean`: the rounding of `arcsin x` in `m` on every finite nonzero `x` of `[-1, 1]`, `±0` to itself, NaN elsewhere) and `AcosGen.spec (m) : AcosSpec32RM m (fn.runM m)` (`AcosSpec.lean`: the rounding of `arccos x` on every finite `x` of `[-1, 1]`, NaN elsewhere), and `AsinGen.cr : CertifiedAsinfCR`, `AcosGen.cr : CertifiedAcosfCR` from them in round-to-nearest; `#print axioms` gives Lean's three and `Mathri.TMD.asinf_cell` (`acosf_cell`). The modules, beside atanf's:

- `ArcFn`: the programs as MathriIR (`asinCPIR`, `acosCPIR`, the kernel `arcKIR` on `t`), their models `asinCPF`, `acosCPF` and the kernel `arcKerM`.
- `ArcRed`: the reduction of a finite `2^-13 ≤ t ≤ 2^199` in mode `m`: `h` within `(3·2^-52 + 2^-100)·|x|` of `x = (t - c)/(1 + t·c)` (`t·c` and `1 + t·c` are rounded: `t` has 53 bits), exact below `2^-6`, `-1/t` from `64` on; `h = 0` exactly when `t = c`.
- `ArcErr`: the evaluation with either sign (`T ± (h + h·q)`, through `acp_y_real` of `Eval` at `±h`), the table `Tn` against enclosures of `π - atan c_i` (`arcTnOK`), and the kernel within `2^-51` of `arctan t` or `π - arctan t`.
- `ArcT`: `s` within `1.6·2^-52` of `√(1 - a²)` (`a·a` exact, `1 - a·a` and the root rounded) and `t` within `3·2^-52` of `τ = a/√(1 - a²)` or `√(1 - a²)/a`, so the kernel is within `2^-49` of `arcsin a`, `arccos a` or `π - arccos a` (about `6·2^-52`, `arc_total`).
- `ArcTiny`: `x·(1 + 2^-26)` in the cell just above `|x|` with `arcsin x` (`Mathri.Real.arcsin_tiny`), and `RN(π)` in the cell of `π`.
- `AsinSpec`, `AcosSpec`: the axioms' cells. A listed input is checked by evaluating the kernel in each mode (`asinNearEval`: in `m` and `m.negate`, for both signs, unless both are exceptions; `acosNearEval`), not in `ℚ`: `t` depends on the mode. Exceptions by their values (`acpExcOK`, `acosExcOK`).
- `AsinGen`, `AcosGen` (written by [`tools/gen_asinf_cr.py`](../tools/gen_asinf_cr.py) `asinf|acosf`): the coefficients, `Tn` and the exceptions; the centres and `T` are atanf's (the script checks that they are equal), with their checks taken from `Gen`.

### `asinf` and `acosf` with FMA: the square-root kernel

With FMA, `mathri_asinf_cr` and `mathri_acosf_cr` run another kernel under the same axioms, with no division: the square-root reduction of [`asinf` and `acosf` p0](#asinf-and-acosf-p0) with the polynomial of the binary64 [`asin`](atan.md) (`P` of degree 13 in `w`, `arcsin z ≈ z + z³·P(z²)` on `[0, 1/2]` within `1.1·2^-57·z`, `Mathri.Atan.F64.P0.SqData`). With `a = |x|`, all in the caller's mode (`Mathri/Atan/F32/CR/CellPoly/SqFn.lean`):

    w = a·a  (a < 1/2),  (1 - a)/2 = fma(a, -1/2, 1/2)  else         both exact
    u = a    (a < 1/2),  √w                             else
    y = fma(u·(K·w), P(w), fma(K, u, C))                              K·w exact

`(K, C)` gives the function with its sign: `asinf` `(±1, 0)` below 1/2 and `(∓2, ±RN(π/2))` above; `acosf` `(∓1, RN(π/2))` below, `(2, 0)` for `x ≥ 1/2` and `(-2, RN(π))` for `x ≤ -1/2`. `a < 1/2` selects `w` and `u`; `K` and `C` are loads from 4-entry tables at the index `2·hi + neg`, picked by integer selects (selects of constants take the floating-point pipes: as `fcsel`s the scalar throughput was 17% worse). The kernel has no branch, one square root and 18 FMAs or products. The specials are the earlier kernel's.

The proof (`SqPoly.lean`: `P` in mode `m` within `0.56·2^-53`; `SqCore.lean`: the last two FMAs; `SqErr.lean`: the four `(K, C)`) bounds the kernel by `(2.1·|K·Z + C| + 1.3·|K|·Z)·2^-52` around `K·arcsin Z + C`, `Z = a` or `√((1 - a)/2)`, which is within `2^-49·|f(x)|` of `asinf` or `acosf` in every case (`asqAsinKer_acc`, `asqAcosKer_acc`; the worst is `asinf` at `a = 1/2`, about `5.7·2^-52` relatively). `SqAsinSpec.lean` and `SqAcosSpec.lean` follow `AsinSpec` and `AcosSpec` with the signed kernel; the listed inputs are evaluated in every mode for both signs (`asqAsinNearEval`, `asqAcosNearEval`). The exceptions are those of the earlier kernel: at `±0x3f083a1a` the new kernel falls on the midpoint above `arcsin|x|` in the directed modes, which rounds right but which the check of a cell's end does not admit. `SqAsinGen` and `SqAcosGen` hold the checks; evaluating the 18-operation kernel at the 24 and 34 listed inputs in six modes takes about 1.5 and 2.5 minutes of CPU. Without FMA, the names run the earlier kernel.

Checked on all 2<sup>32</sup> words in round-to-nearest, down, up and toward zero: 0 wrong for both.

### Rows

With FMA, `mathri_atanf_cr`, `mathri_asinf_cr` and `mathri_acosf_cr` in scalar code and in round-to-nearest run one polynomial for each cell of `|x|`, 16 cells to a binade, with no division. The former programs (above) are called as cold functions for the other inputs (NaN, the infinities, small and large arguments) and in the other rounding modes, so the new ones are correctly rounded in every mode as well. The SPMD versions keep the former programs: a row would be eight gathers.

`atanf` ([`Mathri/Atan/F32/CR/Row/Fn.lean`](../Mathri/Atan/F32/CR/Row/Fn.lean)), on 2<sup>-5</sup> ≤ |x| < 4:

    t0 … t7 = row bits(|x|)/2^19 - 1952 of the table        112 rows
    c = the centre of the cell, from the bits of x
    r = |x| - c                                              exact
    RN32(±(t0 + t1·r + … + t7·r^7))                          Estrin's scheme

`c` comes from `x` alone, so `r` does not wait for the table. `asinf` and `acosf` ([`ArcRow/Fn.lean`](../Mathri/Atan/F32/CR/ArcRow/Fn.lean)), on 2<sup>-6</sup> ≤ |x| < 1:

    c0 … c5, D, M = row bits(|x|)/2^19 - 1936 of the table   96 rows
    a = |x|,  f = √(1 - a)                                   1 - a is exact
    u = x where the mask M is all ones, else f with the sign of x
    p = c0 + c1·a + … + c5·a^5,  d = D with the sign of x
    asinf: RN32(d - u·p),   acosf: RN32((RN(π/2) - d) + u·p)

`u·p` stands for `d - arcsin x` in both forms of a row: `D = 0`, `p ≈ -arcsin(a)/a` below about 0.28, and `p ≈ (π/2 - arcsin a)/√(1 - a)` above, a smooth function up to `a = 1`. The root is computed for every input and picked by a mask, so there is no unpredictable branch.

There is no new axiom: the axioms of the former programs (`atanf_cell`, `asinf_cell`, `acosf_cell`) leave 2<sup>-50</sup> and 2<sup>-49</sup> of room around every input that they do not list. The proof is mostly computation in Lean's kernel, row by row (`rowOK` in `Row/Check.lean` and `ArcRow/Check.lean`):

* the rounding errors of the polynomial, by an analysis of its operations as data (`Mathri.IR.SL.absRun`);
* the polynomial against the function: a Taylor polynomial from the function's differential equation, whose remainder is bounded through its derivative, and the difference of the two polynomials by the sum of its Chebyshev coefficients ([`Mathri/Real/AtanCell.lean`](../Mathri/Real/AtanCell.lean), [`ArcCell.lean`](../Mathri/Real/ArcCell.lean), [`PolyBound.lean`](../Mathri/Real/PolyBound.lean));
* the listed inputs of the axiom, by evaluating the program (`near`).

The tables come from [`tools/gen_atanf_row.py`](../tools/gen_atanf_row.py) and [`tools/gen_asinf_row.py`](../tools/gen_asinf_row.py): interpolants at Chebyshev nodes, rounded, whose constant coefficients then move by a few units in the last place where a listed input would otherwise round wrong. That is why there is no exception list. In the rows 80 to 83 of `asinf`, `D` is not the rounding of π/2 but is moved until the leading term of the polynomial's error vanishes, which brings the rows under the axiom's margin.

Checked against CORE-MATH on all 2<sup>32</sup> words in round-to-nearest, down, up and toward zero: 0 wrong for the three, with the exception flags of the former programs.

### The proof of the axiom

The three axioms are also proved, in the optional target `MathriTMD`; `MathriTMD.atanf_cr`, `asinf_cr` and `acosf_cr` restate the programs' theorems with the proofs: `Mathri.TMD.atanf_cell_proved`, `asinf_cell_proved` and `acosf_cell_proved` in `CellPoly/TMDProofAtan.lean`, `TMDProofAsin.lean` and `TMDProofAcos.lean` have the axioms' statements and rest on Lean's three axioms alone. `atanf_cell` is proved from the input side: [`tools/gen_atanf_cert.py`](../tools/gen_atanf_cert.py) `cell` writes one region per binade of `x`, `2^-12 ≤ x < 2^26`, of the Taylor lanes of `Mathri.LaneGeo.checkA`, checked against every point of the 25-bit grid with the margin `2^-50·arctan x` (`checkCellA` in [`Mathri/F32/CertLane.lean`](../Mathri/F32/CertLane.lean)); a flagged lane must be a listed input, checked with no margin in its cell. From `2^26` on, `arctan x` lies within `2^-26` below `π/2`. `asinf_cell` and `acosf_cell` are proved from the output side, as `asinhf`'s: if `F ± b` leaves its cell, a point `μ` of the grid lies within `b` of `F`, and `x` lies near `sin μ` (`cos μ`); [`tools/gen_asinf_cert.py`](../tools/gen_asinf_cert.py) and [`gen_acosf_cert.py`](../tools/gen_acosf_cert.py) `cell` write the regions of those values as rotations (`Mathri.LaneGeo.checkR`), and an input near a flagged lane is checked directly in its cell by enclosures of `sin` and `cos` at the cell's ends (`CellPoly/CellTrig.lean`). The 38, 13 and 58 certificate modules (`CellPoly/CertAtan/`, `CertAsin/`, `CertAcos/`) take 10–50 s each.

## Interval version

`mathri_atanf_in` returns a strict enclosure `[lo, hi]` of `arctan x` in every rounding mode (`AtanSpec32In` in `Mathri/Atan/Spec.lean`; theorem `Mathri.Atan.atInCPFn_spec`, instance in [`Mathri/Atan/F32/IN/Gen.lean`](../Mathri/Atan/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_atanf_cr` (`Mathri.TMD.atanf_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the FMA-free CellPoly kernel of `mathri_atanf_cr` with the sign of `x`, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): the kernel lies strictly inside the rounding cell of `arctan x` by the axiom and the rational checks of `atanf_cr`. The exceptions of `atanf_cr` and its three hard inputs that its rational check skips (`0x3feefcfb`, `0x45cc6129`, `0x47b8d9fa`) are listed with a binary64 strictly inside their cells (`acpExcOK`). The shell ([`Mathri/Atan/F32/IN/CellFn.lean`](../Mathri/Atan/F32/IN/CellFn.lean)): below 2<sup>-12</sup>, `arctan x` lies strictly between `x` and its neighbour towards zero ([`Mathri/Real/ArcTiny.lean`](../Mathri/Real/ArcTiny.lean)); `±∞` give the binary32 numbers around `±π/2`; NaN gives NaN.

`mathri_asinf_in` and `mathri_acosf_in` return strict enclosures of their functions (`AsinSpec32In`, `AcosSpec32In`; theorems `Mathri.Atan.asinInFn_spec`, `acosInFn_spec` in [`Mathri/Atan/F32/IN/Spec.lean`](../Mathri/Atan/F32/IN/Spec.lean)), in round-to-nearest behind the rounding-mode switch. They are the binary64 kernels of `Mathri.Atan.F32.Fn` without the final rounding, negated for a negative `x` in the odd `asin`, inside the interval shell of [`mathri_sinf_in`](sinf.md#interval-version) ([`Mathri/Atan/F32/IN/Fn.lean`](../Mathri/Atan/F32/IN/Fn.lean)). Below 2<sup>-12</sup>, `arcsin x` lies strictly between `x` and its neighbour away from zero. `±0` give `[x, x]` and `acosf(1)` gives `[+0, +0]`; both give NaN outside `[-1, 1]`.

With FMA they first run the kernel of [`asinf_cr` and `acosf_cr`](#rows) and the neighbour test (`Mathri/Atan/F32/IN/Row.lean`, `Mathri.Atan.F32.IN.RowInst`): the binary64 kernel value gives both ends when no binary32 is within the kernel's error of it, with no axiom. Below 2<sup>-6</sup> (`Mathri/Atan/F32/IN/Low.lean`) the kernel is the Taylor polynomial of degree 7 of `arcsin` in binary64 (`Mathri.Real.arcsin_taylor7`), and for `asin` below 2<sup>-12</sup> the ends are `x` and its neighbour, so tiny inputs cost a vector no scalar call. The other inputs call the programs above, which are also the FMA-free ones.

The strict axioms `Mathri.TMD.asinf_in_tmd` and `acosf_in_tmd` ([`Mathri/Atan/F32/IN/TMD.lean`](../Mathri/Atan/F32/IN/TMD.lean), `tools/tmd_atanf.c <f> in`) take the kernels' bound `12·2^-53·|F|` plus 2<sup>-150</sup>, on every input of the main paths. They list 4 and 16 hard inputs with their ends, which the programs take as exceptions:
- keyed on the word of `|x|` for `asin`, for both signs;
- keyed on the word of `x` for `acos`.

The 2<sup>-150</sup> keeps `+0` out of reach of the kernels' values. `arccos x` is 0 only at 1, and `arcsin x` only at 0.

## Directed rounding modes

`mathri_atanf_p0` (with FMA), `mathri_atanf_p0_any`, `mathri_asinf_p0_any`, `mathri_acosf_p0_any` and their SPMD versions have no rounding-mode guard: they are faithful in every rounding mode. `mathri_atanf_p0` is with FMA, and `mathri_atanf_p0_any` is its FMA-free core (theorems `Mathri.Atan.F32.P0.Inst.atanf_p0_any` and `Mathri.Atan.F32.P0.Work.atanf_p0w_any`, listed in `Mathri.Registry.anyModes32`; proofs in `Mathri/Atan/F32/AnyMode/` and `Mathri/Atan/F32/P0/`); the programs of `asinf` and `acosf` are those on the arctangent core with the last rounding on the words (theorems `Mathri.Atan.F32.Inst.{asinf_p0w,acosf_p0w}_any`; proofs in `Mathri/Atan/F32/AnyMode/`). With FMA the core of `mathri_atanf_p0` takes three more FMAs (`Mathri.Atan.atKFmaIR` in `Mathri/Atan/F32/P0/Core.lean`, shared with `mathri_atan2f_p0`):

    s = fma(q, 64, SH)                 t = (s - SH)·2^-6
    h = (q - t)/fma(q, t, 1)           S = h·h
    y = fma(h·S, fma(S, fma(S, C3, C2), C1), h)
    K = T[i] + y

In any mode it keeps the bound of the FMA-free core, `arctan q/2^50 + 2^-48` (`atKFmaM_spec`, `atKM_spec`), and the kernels take the core as a parameter (`Mathri.Atan.AtCoreOK`), so one proof covers both. Each binary64 operation rounds in the caller's mode and is bounded by twice its round-to-nearest error. Division and square root are bounded by `Mathri.F64.divM_spec` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean)) and `Mathri.F64.sqrtM_err` ([`Mathri/F64/ModeSqrt.lean`](../Mathri/F64/ModeSqrt.lean)). The last rounding, to binary32, is on the words (`Mathri.F32.rndWF`, see [expf.md](expf.md#directed-rounding-modes)); in `mathri_atanf_p0` it is `Mathri.F32.rndBIR`, the hardware's conversion in round-to-nearest and the rounding on the words in the other modes.

Two changes to the programs come from the directed modes:
- **Tiny inputs.** In a directed mode, `s = RM(64q + SH)` takes `i = ⌊64q⌋` or `⌈64q⌉`. For a tiny `q`, round-up gives `i = 1`, and `arctan Q` becomes a difference of two terms near 1/64. So `atanf_p0` and `asinf_p0` return `x` itself below `2^-12`, which is what round-to-nearest returned there. This branch alone can raise underflow, which `_p0` does not promise (its flags are unspecified).
- **Signed zeros.** In round-down, `+0 + -0 = -0`. So the programs clear the sign of the kernel's result before they apply that of `x`, and `acosf(1)` is `+0` in every mode.

Every kernel is within `2^-30` relative. Round-to-nearest results stay faithful, but with FMA those of `mathri_atanf_p0` may differ from those of before.

On the M4, without FMA and with the rounding on the words in every mode, in round-to-nearest:
- `atanf`: 19.7 / 3.4 with the guard, 21.7 / 4.1 without.
- `asinf`: 23.8 / 3.6 with the guard, 24.9 / 4.0 without.
- `acosf`: 21.6 / 3.7 with the guard, 24.9 / 4.5 without.
- The x16 versions go from about 2.2–2.7 to 2.8–3.2 ns per element.

In round-down the scalar functions were 21.3 / 4.0, 24.9 / 4.1 and 24.7 / 4.4, where the guard's mode switch cost 37.4 / 37.1, 41.1 / 41.4 and 40.0 / 39.8.

`mathri_atanf_cr`, `mathri_asinf_cr`, `mathri_acosf_cr` and their SPMD versions have no guard either: the programs are correctly rounded in every mode ([Correct rounding](#correct-rounding)).

On an AMD Zen 5 (x86-64, AVX-512, MinGW gcc 15, `-O2 -march=native -ffp-contract=off`, and `-frounding-math` for the directed modes), latency / throughput in ns, `atanf` on `|x| ≤ π/2`, `asinf` and `acosf` on `|x| ≤ 1`. The previous program is the guarded one, which took the directed modes from `mathri_<f>_in` behind a mode switch. Round-to-nearest: the minimum of six alternating runs in each of two code layouts. Directed modes: the minimum of three runs.

| Function | RN | RD | RU | RZ |

|---|---|---|---|---|

| `mathri_atanf_cr` | 12.9 / 4.25 | 13.0 / 4.48 | 12.9 / 4.35 | 13.0 / 4.41 |

| previous | 18.2 / 4.00 | 25.6 / 48.42 | 25.5 / 46.89 | 25.9 / 46.91 |

| `mathri_atanf_cr_x4` | 23.6 / 1.84 | 24.2 / 1.88 | 23.9 / 1.86 | 23.8 / 1.84 |

| previous | 20.1 / 2.23 | 41.9 / 7.46 | 42.8 / 7.48 | 43.3 / 7.69 |

| `mathri_atanf_cr_x8` | 25.7 / 1.28 | 26.2 / 1.30 | 25.9 / 1.30 | 26.0 / 1.29 |

| previous | 24.3 / 1.26 | 49.9 / 4.29 | 50.4 / 4.30 | 51.2 / 4.32 |

| `mathri_atanf_cr_x16` | 31.9 / 1.03 | 32.4 / 1.08 | 32.4 / 1.07 | 31.9 / 1.06 |

| previous | 33.8 / 1.25 | 71.1 / 3.38 | 71.7 / 3.41 | 72.3 / 3.40 |



| Function | RN | RD | RU | RZ |

|---|---|---|---|---|

| `mathri_asinf_cr` | 22.2 / 5.00 | 0.9 / 5.12 † | 0.9 / 5.17 † | 22.0 / 5.11 |

| previous | 22.9 / 4.90 | 21.0 / 22.45 | 20.8 / 22.46 | 31.5 / 22.42 |

| `mathri_asinf_cr_x4` | 31.7 / 2.79 | 32.7 / 2.81 | 7.4 / 2.81 † | 32.1 / 2.79 |

| previous | 28.1 / 3.35 | 48.5 / 8.96 | 21.2 / 8.98 | 51.2 / 9.13 |

| `mathri_asinf_cr_x8` | 34.8 / 1.79 | 35.4 / 1.80 | 17.8 / 1.81 | 35.0 / 1.80 |

| previous | 32.7 / 2.02 | 53.4 / 5.41 | 29.8 / 5.41 | 63.7 / 5.40 |

| `mathri_asinf_cr_x16` | 40.0 / 1.62 | 41.1 / 1.64 | 41.2 / 1.66 | 40.8 / 1.65 |

| previous | 38.8 / 1.57 | 81.0 / 4.02 | 82.1 / 4.03 | 82.5 / 4.02 |



| Function | RN | RD | RU | RZ |

|---|---|---|---|---|

| `mathri_acosf_cr` | 21.9 / 4.92 | 22.0 / 5.13 | 0.9 / 5.14 † | 21.9 / 5.15 |

| previous | 21.5 / 6.19 | 34.2 / 21.84 | 20.8 / 22.00 | 34.2 / 21.76 |

| `mathri_acosf_cr_x4` | 32.2 / 2.93 | 32.4 / 2.96 | 7.4 / 2.97 † | 32.3 / 2.93 |

| previous | 25.5 / 3.08 | 49.2 / 8.65 | 21.3 / 8.71 | 50.3 / 8.84 |

| `mathri_acosf_cr_x8` | 35.2 / 2.11 | 35.1 / 2.13 | 8.7 / 2.14 † | 35.1 / 2.16 |

| previous | 29.8 / 1.91 | 61.0 / 5.20 | 22.9 / 5.25 | 61.8 / 5.21 |

| `mathri_acosf_cr_x16` | 40.6 / 1.68 | 41.5 / 1.70 | 31.0 / 1.70 | 41.1 / 1.70 |

| previous | 39.3 / 1.64 | 83.0 / 4.10 | 60.6 / 4.12 | 84.6 / 4.16 |

† The chained inputs of the latency loop fall onto a short path (asinf in round-down and round-up, acosf in round-up), so these latencies are not those of a typical input. The previous programs' round-up latencies are short in the same way.

In the directed modes the new programs cost what they cost in round-to-nearest: 3–11 times the previous throughput for the scalar functions, 2.0–3.4 times at 16 lanes. In round-to-nearest most cells are within the 5–10% that code layout alone moves them, but some move further.

Gains in round-to-nearest:
- `atanf`: scalar latency 18.2 → 12.9 ns. Throughput 2.23 → 1.84 at 4 lanes and 1.25 → 1.03 at 16.
- `asinf` and `acosf`: throughput at 4 lanes (3.35 → 2.79, 3.08 → 2.93).

Known issues, in round-to-nearest:
- `atanf`: scalar throughput 4.00 → 4.25 ns (+6%).
- `asinf`: latency +13% at 4 lanes (28.1 → 31.7 ns) and +6% at 8.
- `acosf`: latency +27% at 4 lanes (25.5 → 32.2 ns) and +18% at 8. Throughput +10% at 8 lanes (1.91 → 2.11), in both layouts.

As for `logf` ([logf.md](logf.md#directed-rounding-modes)), these are left to the vector layer's table lookups. The vector layer does them lane by lane, without a gather instruction, and the kernels look up two tables, `c_i` and `T_i`.

