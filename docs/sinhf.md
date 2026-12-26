# `mathri_sinhf_*`, `mathri_coshf_*`, `mathri_tanhf_*`: binary32 hyperbolic functions

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

`coshf_p0`, `sinhf_in` and `coshf_in` with FMA changed after these measurements.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `sinhf` | [-π/2, π/2] | 40.7 / 11.2 | 40.6 / 11.1 | 40.5 / 11.1 | 40.6 / 11.1 |
| | All (log-uniform) | 29.6 / 21.4 | 29.6 / 21.4 | 29.6 / 21.4 | 29.6 / 21.4 |
| glibc `sinhf` | [-π/2, π/2] | 115 / 34.5 | 115 / 34.4 | 114 / 34.3 | 114 / 34.5 |
| | All (log-uniform) | 40.7 / 29.5 | 45.5 / 34.7 | 45.4 / 34.6 | 36.0 / 25.1 |
| musl `sinhf` | [-π/2, π/2] | 120 / 33.5 | 120 / 30.9 | 120 / 30.8 | 120 / 30.8 |
| | All (log-uniform) | 39.6 / 28.0 | 39.3 / 27.4 | 39.3 / 27.4 | 39.4 / 27.2 |
| LLVM-libc `sinhf` | [-π/2, π/2] | 50.5 / 9.3 | 50.5 / 10.2 | 50.5 / 10.2 | 50.5 / 10.2 |
| | All (log-uniform) | 43.2 / 31.6 | 38.7 / 27.9 | 39.2 / 28.6 | 34.6 / 24.7 |
| CORE-MATH `sinhf` | [-π/2, π/2] | 46.8 / 10.0 | 47.0 / 10.0 | 47.0 / 10.0 | 47.0 / 10.0 |
| | All (log-uniform) | 27.2 / 19.8 | 27.2 / 19.8 | 27.2 / 19.9 | 27.2 / 19.8 |
| `mathri_sinhf_cr` | [-π/2, π/2] | 33.2 / 5.2<br>(73.9 / 15.2) | 33.2 / 5.2<br>(86.1 / 13.2) | 33.2 / 5.2<br>(86.1 / 13.2) | 33.2 / 5.2<br>(86.1 / 13.2) |
| | All (log-uniform) | 31.4 / 19.6<br>(45.8 / 18.8) | 31.4 / 19.5<br>(35.3 / 19.2) | 31.5 / 19.5<br>(35.3 / 19.0) | 31.4 / 19.5<br>(35.3 / 19.1) |
| `mathri_sinhf_cr_x4` | [-π/2, π/2] | 45.6 / 3.3<br>(100 / 10.4) | 45.6 / 3.3<br>(100 / 10.5) | 45.6 / 3.3<br>(100 / 10.5) | 45.6 / 3.3<br>(100 / 10.5) |
| | All (log-uniform) | 55.3 / 9.3<br>(55.7 / 6.8) | 55.8 / 9.4<br>(55.7 / 7.0) | 55.5 / 9.3<br>(55.9 / 6.8) | 55.9 / 9.3<br>(55.8 / 6.8) |
| `mathri_sinhf_cr_x8` | [-π/2, π/2] | 72.8 / 3.6<br>(132 / 10.1) | 72.8 / 3.6<br>(133 / 10.1) | 72.8 / 3.6<br>(132 / 10.1) | 72.9 / 3.6<br>(132 / 10.0) |
| | All (log-uniform) | 111 / 8.4<br>(106 / 7.8) | 111 / 8.4<br>(106 / 8.0) | 110 / 8.4<br>(106 / 8.0) | 111 / 8.4<br>(106 / 7.9) |
| `mathri_sinhf_cr_x16` | [-π/2, π/2] | 80.3 / 3.5<br>(198 / 10.0) | 80.2 / 3.5<br>(195 / 9.6) | 80.1 / 3.5<br>(195 / 9.7) | 80.1 / 3.5<br>(195 / 9.6) |
| | All (log-uniform) | 186 / 10.0<br>(183 / 9.2) | 185 / 10.0<br>(185 / 9.3) | 185 / 9.9<br>(184 / 9.2) | 185 / 9.9<br>(184 / 9.2) |
| `mathri_sinhf_p0` | [-π/2, π/2] | —<br>(60.6 / 8.9) | —<br>(86.2 / 16.4) | —<br>(86.2 / 16.4) | —<br>(86.2 / 16.3) |
| | All (log-uniform) | —<br>(50.2 / 18.1) | —<br>(51.5 / 20.5) | —<br>(51.5 / 20.5) | —<br>(51.5 / 20.6) |
| `mathri_sinhf_p0_x4` | [-π/2, π/2] | —<br>(57.8 / 4.8) | —<br>(105 / 15.0) | —<br>(105 / 14.9) | —<br>(105 / 14.9) |
| | All (log-uniform) | —<br>(58.6 / 5.7) | —<br>(72.8 / 9.1) | —<br>(72.7 / 9.1) | —<br>(72.9 / 9.1) |
| `mathri_sinhf_p0_x8` | [-π/2, π/2] | —<br>(86.4 / 4.6) | —<br>(188 / 15.7) | —<br>(188 / 15.7) | —<br>(188 / 15.7) |
| | All (log-uniform) | —<br>(87.7 / 5.3) | —<br>(141 / 10.4) | —<br>(140 / 10.4) | —<br>(141 / 10.4) |
| `mathri_sinhf_p0_x16` | [-π/2, π/2] | —<br>(108 / 4.9) | —<br>(259 / 13.8) | —<br>(259 / 13.9) | —<br>(259 / 13.9) |
| | All (log-uniform) | —<br>(112 / 5.3) | —<br>(209 / 10.7) | —<br>(208 / 10.7) | —<br>(209 / 10.7) |
| `mathri_sinhf_p2_x4` | [-π/2, π/2] | 45.4 / 5.6<br>(—) | 92.8 / 12.9<br>(—) | 92.7 / 12.9<br>(—) | 92.8 / 12.9<br>(—) |
| | All (log-uniform) | 33.3 / 4.5<br>(—) | 64.4 / 8.6<br>(—) | 64.3 / 8.6<br>(—) | 64.5 / 8.5<br>(—) |
| `mathri_sinhf_p2_x8` | [-π/2, π/2] | 69.7 / 3.9<br>(—) | 175 / 14.3<br>(—) | 175 / 14.3<br>(—) | 175 / 14.3<br>(—) |
| | All (log-uniform) | 65.4 / 3.4<br>(—) | 131 / 9.6<br>(—) | 131 / 9.7<br>(—) | 131 / 9.6<br>(—) |
| `mathri_sinhf_p2_x16` | [-π/2, π/2] | 81.1 / 3.2<br>(—) | 232 / 12.5<br>(—) | 233 / 12.5<br>(—) | 233 / 12.5<br>(—) |
| | All (log-uniform) | 89.9 / 3.7<br>(—) | 202 / 10.5<br>(—) | 201 / 10.6<br>(—) | 200 / 10.4<br>(—) |
| `mathri_sinhf_in` | [-π/2, π/2] | 61.1 / 9.2<br>(88.9 / 18.8) | 101 / 16.1<br>(101 / 15.5) | 101 / 16.1<br>(101 / 15.5) | 101 / 16.1<br>(101 / 15.5) |
| | All (log-uniform) | 32.0 / 22.2<br>(32.4 / 20.2) | 34.1 / 19.9<br>(33.9 / 19.2) | 33.9 / 19.9<br>(33.9 / 19.2) | 34.0 / 19.9<br>(33.8 / 19.2) |
| `mathri_sinhf_in_x4` | [-π/2, π/2] | 60.7 / 6.0<br>(119 / 17.4) | 110 / 12.2<br>(110 / 12.3) | 110 / 12.2<br>(110 / 12.2) | 110 / 12.2<br>(110 / 12.3) |
| | All (log-uniform) | 53.8 / 10.4<br>(57.5 / 10.0) | 59.2 / 8.8<br>(58.9 / 8.9) | 59.3 / 8.9<br>(58.7 / 8.8) | 59.4 / 8.8<br>(58.6 / 8.7) |
| `mathri_sinhf_in_x8` | [-π/2, π/2] | 86.3 / 5.6<br>(179 / 16.3) | 142 / 11.9<br>(141 / 11.9) | 141 / 11.8<br>(141 / 11.9) | 142 / 12.0<br>(141 / 11.8) |
| | All (log-uniform) | 109 / 9.5<br>(115 / 10.1) | 113 / 9.1<br>(110 / 9.0) | 112 / 9.0<br>(110 / 9.0) | 113 / 9.0<br>(110 / 8.9) |
| `mathri_sinhf_in_x16` | [-π/2, π/2] | 108 / 5.7<br>(272 / 15.6) | 208 / 10.8<br>(207 / 10.9) | 206 / 10.8<br>(207 / 10.9) | 206 / 10.8<br>(207 / 10.8) |
| | All (log-uniform) | 211 / 12.1<br>(217 / 12.4) | 191 / 10.3<br>(196 / 10.4) | 191 / 10.3<br>(195 / 10.4) | 191 / 10.2<br>(195 / 10.4) |
| Apple `coshf` | [-π/2, π/2] | 37.5 / 7.5 | 37.5 / 7.5 | 37.5 / 7.5 | 37.5 / 7.5 |
| | All (log-uniform) | 27.8 / 20.0 | 27.9 / 20.0 | 27.9 / 20.1 | 27.8 / 20.0 |
| glibc `coshf` | [-π/2, π/2] | 67.9 / 15.3 | 68.1 / 15.2 | 67.5 / 15.2 | 67.9 / 15.2 |
| | All (log-uniform) | 39.8 / 30.6 | 35.9 / 26.5 | 39.8 / 30.6 | 36.0 / 26.3 |
| musl `coshf` | [-π/2, π/2] | 90.1 / 28.3 | 90.3 / 28.2 | 89.9 / 28.2 | 89.9 / 28.3 |
| | All (log-uniform) | 29.7 / 22.9 | 30.0 / 22.8 | 29.8 / 22.5 | 30.0 / 22.8 |
| LLVM-libc `coshf` | [-π/2, π/2] | 60.1 / 9.0 | 60.1 / 9.0 | 60.0 / 9.0 | 60.2 / 9.0 |
| | All (log-uniform) | 35.3 / 26.6 | 25.9 / 20.0 | 35.3 / 26.7 | 25.6 / 20.1 |
| CORE-MATH `coshf` | [-π/2, π/2] | 47.1 / 9.9 | 46.9 / 9.9 | 46.9 / 10.0 | 46.9 / 9.9 |
| | All (log-uniform) | 26.1 / 19.8 | 26.1 / 19.9 | 26.0 / 19.9 | 26.1 / 19.8 |
| `mathri_coshf_cr` | [-π/2, π/2] | 33.2 / 5.2<br>(62.9 / 13.5) | 33.2 / 5.2<br>(83.6 / 12.0) | 33.2 / 5.2<br>(83.7 / 12.0) | 33.2 / 5.2<br>(83.7 / 12.0) |
| | All (log-uniform) | 23.4 / 19.6<br>(43.9 / 20.3) | 24.4 / 20.6<br>(24.4 / 18.9) | 24.5 / 20.5<br>(24.3 / 18.9) | 24.1 / 20.1<br>(24.3 / 18.9) |
| `mathri_coshf_cr_x4` | [-π/2, π/2] | 45.5 / 3.3<br>(92.8 / 8.6) | 45.7 / 3.3<br>(92.8 / 8.6) | 45.7 / 3.3<br>(92.8 / 8.6) | 45.7 / 3.3<br>(92.8 / 8.6) |
| | All (log-uniform) | 46.7 / 8.6<br>(50.5 / 6.8) | 49.9 / 9.5<br>(50.5 / 6.8) | 49.8 / 9.5<br>(50.4 / 6.8) | 49.5 / 9.5<br>(50.4 / 6.8) |
| `mathri_coshf_cr_x8` | [-π/2, π/2] | 72.5 / 3.6<br>(121 / 7.9) | 72.5 / 3.6<br>(121 / 7.9) | 72.5 / 3.6<br>(121 / 7.9) | 72.5 / 3.6<br>(121 / 7.9) |
| | All (log-uniform) | 94.0 / 7.5<br>(99.7 / 6.5) | 100 / 8.2<br>(99.7 / 6.4) | 101 / 8.2<br>(99.5 / 6.4) | 101 / 8.1<br>(99.7 / 6.5) |
| `mathri_coshf_cr_x16` | [-π/2, π/2] | 80.1 / 3.5<br>(159 / 7.7) | 80.4 / 3.5<br>(159 / 7.6) | 80.4 / 3.5<br>(161 / 7.6) | 79.9 / 3.5<br>(159 / 7.6) |
| | All (log-uniform) | 159 / 8.3<br>(143 / 7.2) | 180 / 9.3<br>(143 / 7.1) | 179 / 9.3<br>(146 / 7.1) | 180 / 9.3<br>(146 / 7.2) |
| `mathri_coshf_p0` | [-π/2, π/2] | 52.1 / 10.5<br>(49.9 / 8.2) | 64.7 / 10.5<br>(74.5 / 13.6) | 64.7 / 10.5<br>(74.5 / 13.6) | 64.7 / 10.5<br>(74.4 / 13.6) |
| | All (log-uniform) | 37.8 / 19.0<br>(36.1 / 18.0) | 42.9 / 19.3<br>(48.0 / 20.9) | 43.1 / 19.5<br>(48.1 / 20.9) | 43.0 / 19.3<br>(48.0 / 20.9) |
| `mathri_coshf_p0_x4` | [-π/2, π/2] | 63.8 / 7.6<br>(56.1 / 4.8) | 77.1 / 10.3<br>(88.1 / 12.1) | 77.0 / 10.3<br>(88.0 / 12.1) | 77.1 / 10.3<br>(88.0 / 12.1) |
| | All (log-uniform) | 64.3 / 8.4<br>(56.5 / 5.4) | 77.0 / 10.7<br>(87.9 / 12.4) | 77.0 / 10.7<br>(87.9 / 12.4) | 77.1 / 10.7<br>(87.8 / 12.4) |
| `mathri_coshf_p0_x8` | [-π/2, π/2] | 104 / 7.5<br>(83.7 / 4.5) | 121 / 10.1<br>(147 / 11.9) | 121 / 10.0<br>(147 / 11.9) | 121 / 10.1<br>(147 / 11.8) |
| | All (log-uniform) | 105 / 7.7<br>(86.0 / 4.8) | 123 / 10.3<br>(149 / 12.2) | 123 / 10.4<br>(149 / 12.3) | 123 / 10.3<br>(149 / 12.2) |
| `mathri_coshf_p0_x16` | [-π/2, π/2] | 145 / 8.1<br>(106 / 4.5) | 179 / 10.7<br>(221 / 11.7) | 179 / 10.7<br>(222 / 11.4) | 179 / 10.7<br>(221 / 11.6) |
| | All (log-uniform) | 149 / 8.3<br>(109 / 5.0) | 183 / 10.7<br>(225 / 12.1) | 184 / 10.8<br>(225 / 12.0) | 183 / 10.8<br>(225 / 11.7) |
| `mathri_coshf_p0_tab` | [-π/2, π/2] | 28.9 / 5.1<br>(—) | 64.6 / 11.0<br>(—) | 64.5 / 11.0<br>(—) | 64.5 / 11.0<br>(—) |
| | All (log-uniform) | 26.4 / 18.9<br>(—) | 43.8 / 20.4<br>(—) | 43.9 / 20.5<br>(—) | 43.3 / 20.4<br>(—) |
| `mathri_coshf_p2_x4` | [-π/2, π/2] | 38.1 / 2.0<br>(48.6 / 2.8) | 77.0 / 10.3<br>(88.1 / 12.2) | 77.0 / 10.3<br>(88.3 / 12.2) | 77.0 / 10.3<br>(88.2 / 12.1) |
| | All (log-uniform) | 42.3 / 3.9<br>(51.5 / 4.3) | 76.9 / 10.7<br>(87.9 / 12.5) | 76.9 / 10.7<br>(88.1 / 12.5) | 76.9 / 10.7<br>(87.9 / 12.5) |
| `mathri_coshf_p2_x8` | [-π/2, π/2] | 59.8 / 2.3<br>(70.4 / 3.0) | 135 / 10.5<br>(148 / 11.9) | 135 / 10.5<br>(147 / 11.8) | 134 / 10.6<br>(147 / 11.9) |
| | All (log-uniform) | 65.1 / 2.9<br>(74.7 / 3.7) | 137 / 10.8<br>(149 / 12.2) | 137 / 10.7<br>(149 / 12.2) | 137 / 10.8<br>(149 / 12.2) |
| `mathri_coshf_p2_x16` | [-π/2, π/2] | 63.6 / 2.1<br>(78.3 / 2.8) | 194 / 11.3<br>(221 / 11.7) | 193 / 11.3<br>(221 / 11.6) | 194 / 11.3<br>(221 / 11.6) |
| | All (log-uniform) | 71.5 / 2.8<br>(84.8 / 3.4) | 198 / 11.2<br>(225 / 11.9) | 199 / 11.1<br>(225 / 12.0) | 198 / 11.2<br>(226 / 12.0) |
| `mathri_coshf_in` | [-π/2, π/2] | 61.2 / 9.3<br>(84.2 / 16.9) | 98.8 / 15.0<br>(98.7 / 14.4) | 98.8 / 15.0<br>(98.8 / 14.4) | 98.8 / 14.9<br>(98.8 / 14.4) |
| | All (log-uniform) | 28.5 / 22.0<br>(26.8 / 19.1) | 30.3 / 19.6<br>(30.0 / 19.1) | 30.3 / 19.6<br>(29.9 / 19.2) | 30.4 / 19.7<br>(30.4 / 19.0) |
| `mathri_coshf_in_x4` | [-π/2, π/2] | 61.4 / 6.1<br>(95.8 / 14.1) | 105 / 11.6<br>(105 / 11.4) | 105 / 11.6<br>(105 / 11.4) | 105 / 11.6<br>(105 / 11.5) |
| | All (log-uniform) | 52.0 / 9.9<br>(53.5 / 8.5) | 57.6 / 8.3<br>(56.1 / 7.9) | 57.6 / 8.2<br>(56.0 / 7.9) | 57.5 / 8.3<br>(56.4 / 7.8) |
| `mathri_coshf_in_x8` | [-π/2, π/2] | 88.0 / 5.8<br>(141 / 12.9) | 138 / 10.7<br>(138 / 10.6) | 138 / 10.7<br>(138 / 10.6) | 138 / 10.7<br>(138 / 10.6) |
| | All (log-uniform) | 110 / 9.5<br>(105 / 8.9) | 105 / 7.8<br>(103 / 7.8) | 105 / 7.8<br>(103 / 7.8) | 105 / 7.8<br>(103 / 7.8) |
| `mathri_coshf_in_x16` | [-π/2, π/2] | 115 / 6.0<br>(222 / 12.6) | 187 / 10.1<br>(188 / 10.2) | 187 / 10.1<br>(188 / 10.1) | 187 / 10.1<br>(188 / 10.1) |
| | All (log-uniform) | 216 / 12.5<br>(189 / 10.8) | 165 / 9.0<br>(168 / 9.0) | 165 / 8.9<br>(168 / 9.1) | 165 / 8.9<br>(168 / 9.0) |
| Apple `tanhf` | [-π/2, π/2] | 70.3 / 20.2 | 70.3 / 20.3 | 70.3 / 20.3 | 70.4 / 20.3 |
| | All (log-uniform) | 29.3 / 21.1 | 29.3 / 21.1 | 29.3 / 21.1 | 29.3 / 21.1 |
| glibc `tanhf` | [-π/2, π/2] | 134 / 35.5 | 133 / 35.5 | 133 / 35.4 | 133 / 35.4 |
| | All (log-uniform) | 44.1 / 27.2 | 44.1 / 27.1 | 44.2 / 27.1 | 44.1 / 27.1 |
| musl `tanhf` | [-π/2, π/2] | 128 / 29.6 | 128 / 29.0 | 128 / 29.0 | 128 / 29.1 |
| | All (log-uniform) | 47.9 / 25.1 | 48.0 / 24.7 | 48.0 / 24.8 | 48.1 / 24.6 |
| LLVM-libc `tanhf` | [-π/2, π/2] | 52.3 / 9.3 | 52.6 / 9.3 | 52.5 / 9.3 | 52.4 / 9.3 |
| | All (log-uniform) | 37.7 / 28.7 | 37.7 / 28.6 | 37.6 / 28.9 | 37.8 / 28.6 |
| CORE-MATH `tanhf` | [-π/2, π/2] | 40.7 / 8.0 | 40.8 / 8.0 | 40.7 / 8.0 | 40.8 / 8.1 |
| | All (log-uniform) | 25.4 / 17.9 | 25.5 / 17.9 | 25.4 / 18.0 | 25.4 / 18.0 |
| `mathri_tanhf_cr` | [-π/2, π/2] | 48.7 / 6.7<br>(84.0 / 17.1) | 48.7 / 6.7<br>(82.1 / 12.7) | 48.7 / 6.7<br>(82.0 / 12.7) | 48.6 / 6.7<br>(82.1 / 12.7) |
| | All (log-uniform) | 30.8 / 20.5<br>(65.3 / 22.1) | 30.8 / 20.3<br>(33.8 / 18.6) | 30.8 / 20.4<br>(33.9 / 18.6) | 30.8 / 20.3<br>(33.8 / 18.5) |
| `mathri_tanhf_cr_x4` | [-π/2, π/2] | 68.0 / 7.3<br>(91.2 / 9.2) | 67.9 / 7.2<br>(91.5 / 9.1) | 67.9 / 7.2<br>(91.5 / 9.2) | 67.9 / 7.2<br>(91.6 / 9.2) |
| | All (log-uniform) | 116 / 23.4<br>(48.2 / 6.1) | 116 / 23.4<br>(48.2 / 6.0) | 116 / 23.4<br>(48.2 / 6.0) | 116 / 23.4<br>(48.3 / 5.9) |
| `mathri_tanhf_cr_x8` | [-π/2, π/2] | 109 / 8.2<br>(122 / 8.8) | 108 / 8.2<br>(123 / 8.6) | 109 / 8.2<br>(122 / 8.6) | 109 / 8.2<br>(122 / 8.7) |
| | All (log-uniform) | 228 / 25.8<br>(95.0 / 6.2) | 229 / 25.7<br>(94.9 / 6.2) | 229 / 25.7<br>(94.7 / 6.3) | 229 / 25.8<br>(94.7 / 6.3) |
| `mathri_tanhf_cr_x16` | [-π/2, π/2] | 156 / 7.9<br>(170 / 8.6) | 156 / 7.8<br>(170 / 8.8) | 156 / 7.8<br>(170 / 8.7) | 157 / 7.8<br>(171 / 8.7) |
| | All (log-uniform) | 471 / 28.7<br>(157 / 7.7) | 470 / 28.6<br>(158 / 7.7) | 470 / 28.6<br>(160 / 7.8) | 470 / 28.6<br>(158 / 7.7) |
| `mathri_tanhf_cr_cp_x4` | [-π/2, π/2] | 85.2 / 8.4<br>(—) | 84.3 / 8.3<br>(—) | 85.9 / 8.4<br>(—) | 86.0 / 8.4<br>(—) |
| | All (log-uniform) | 46.2 / 6.0<br>(—) | 46.0 / 6.0<br>(—) | 45.5 / 6.0<br>(—) | 46.0 / 6.0<br>(—) |
| `mathri_tanhf_cr_cp_x8` | [-π/2, π/2] | 116 / 8.1<br>(—) | 116 / 8.1<br>(—) | 116 / 8.0<br>(—) | 116 / 8.1<br>(—) |
| | All (log-uniform) | 90.1 / 6.1<br>(—) | 90.2 / 6.1<br>(—) | 90.4 / 6.1<br>(—) | 90.1 / 6.0<br>(—) |
| `mathri_tanhf_cr_cp_x16` | [-π/2, π/2] | 153 / 7.9<br>(—) | 156 / 8.2<br>(—) | 155 / 8.2<br>(—) | 155 / 8.0<br>(—) |
| | All (log-uniform) | 150 / 7.3<br>(—) | 151 / 7.3<br>(—) | 150 / 7.4<br>(—) | 147 / 7.6<br>(—) |
| `mathri_tanhf_p0` | [-π/2, π/2] | 71.5 / 10.7<br>(71.4 / 10.7) | 86.8 / 15.2<br>(96.5 / 17.4) | 86.8 / 15.2<br>(96.6 / 17.4) | 86.8 / 15.2<br>(96.6 / 17.4) |
| | All (log-uniform) | 58.2 / 18.8<br>(58.1 / 18.8) | 67.0 / 23.1<br>(71.5 / 23.9) | 66.9 / 23.1<br>(71.5 / 23.9) | 67.0 / 23.1<br>(71.5 / 23.9) |
| `mathri_tanhf_p0_x4` | [-π/2, π/2] | 68.4 / 5.7<br>(68.8 / 5.7) | 92.8 / 13.2<br>(105 / 14.9) | 92.9 / 13.2<br>(105 / 14.9) | 92.9 / 13.3<br>(105 / 14.9) |
| | All (log-uniform) | 69.0 / 6.5<br>(69.0 / 6.4) | 92.5 / 13.2<br>(103 / 15.3) | 92.5 / 13.2<br>(103 / 15.3) | 92.5 / 13.2<br>(103 / 15.3) |
| `mathri_tanhf_p0_x8` | [-π/2, π/2] | 97.4 / 5.7<br>(97.4 / 5.7) | 162 / 13.7<br>(177 / 15.2) | 162 / 13.8<br>(177 / 15.2) | 162 / 13.7<br>(177 / 15.1) |
| | All (log-uniform) | 98.8 / 6.0<br>(98.8 / 6.0) | 159 / 13.4<br>(174 / 14.8) | 159 / 13.5<br>(173 / 14.9) | 159 / 13.4<br>(174 / 14.9) |
| `mathri_tanhf_p0_x16` | [-π/2, π/2] | 119 / 5.6<br>(119 / 5.7) | 254 / 14.0<br>(266 / 14.7) | 252 / 14.0<br>(266 / 14.7) | 254 / 14.0<br>(265 / 14.7) |
| | All (log-uniform) | 124 / 5.8<br>(124 / 5.7) | 255 / 13.8<br>(270 / 14.8) | 255 / 13.8<br>(270 / 14.7) | 255 / 13.8<br>(269 / 14.7) |
| `mathri_tanhf_p3_x4` | [-π/2, π/2] | 48.8 / 2.2<br>(—) | 68.9 / 7.3<br>(—) | 69.0 / 7.3<br>(—) | 68.8 / 7.3<br>(—) |
| | All (log-uniform) | 51.0 / 3.3<br>(—) | 116 / 23.8<br>(—) | 116 / 23.9<br>(—) | 116 / 23.9<br>(—) |
| `mathri_tanhf_p3_x8` | [-π/2, π/2] | 71.7 / 2.4<br>(—) | 122 / 9.1<br>(—) | 123 / 9.0<br>(—) | 123 / 9.1<br>(—) |
| | All (log-uniform) | 73.0 / 2.8<br>(—) | 245 / 26.8<br>(—) | 245 / 26.8<br>(—) | 245 / 26.8<br>(—) |
| `mathri_tanhf_p3_x16` | [-π/2, π/2] | 74.0 / 2.3<br>(—) | 171 / 8.3<br>(—) | 170 / 8.3<br>(—) | 171 / 8.3<br>(—) |
| | All (log-uniform) | 76.5 / 2.7<br>(—) | 485 / 29.5<br>(—) | 486 / 29.5<br>(—) | 485 / 29.5<br>(—) |
| `mathri_tanhf_p6` | [-π/2, π/2] | 39.2 / 5.5<br>(45.7 / 6.1) | 48.9 / 8.5<br>(96.5 / 17.4) | 49.0 / 8.5<br>(96.5 / 17.4) | 49.0 / 8.5<br>(96.5 / 17.4) |
| | All (log-uniform) | 39.1 / 5.5<br>(45.5 / 6.2) | 30.8 / 22.1<br>(71.6 / 23.9) | 30.9 / 22.2<br>(71.5 / 23.8) | 30.9 / 22.2<br>(71.6 / 23.9) |
| `mathri_tanhf_p6_x4` | [-π/2, π/2] | 39.8 / 1.6<br>(46.0 / 2.0) | 69.0 / 7.2<br>(105 / 15.0) | 69.0 / 7.3<br>(105 / 14.9) | 68.7 / 7.3<br>(105 / 14.9) |
| | All (log-uniform) | 39.8 / 1.6<br>(45.7 / 2.0) | 115 / 23.8<br>(103 / 15.3) | 115 / 23.8<br>(103 / 15.3) | 115 / 23.8<br>(103 / 15.3) |
| `mathri_tanhf_p6_x8` | [-π/2, π/2] | 61.7 / 1.7<br>(69.6 / 2.1) | 123 / 9.1<br>(177 / 15.1) | 123 / 9.1<br>(176 / 15.1) | 123 / 9.1<br>(177 / 15.1) |
| | All (log-uniform) | 61.8 / 1.8<br>(69.7 / 2.1) | 244 / 26.7<br>(174 / 14.8) | 244 / 26.7<br>(174 / 14.7) | 244 / 26.7<br>(174 / 14.7) |
| `mathri_tanhf_p6_x16` | [-π/2, π/2] | 64.7 / 1.8<br>(74.7 / 2.1) | 170 / 8.2<br>(266 / 14.7) | 170 / 8.2<br>(265 / 14.7) | 171 / 8.2<br>(266 / 14.7) |
| | All (log-uniform) | 64.8 / 1.8<br>(75.0 / 2.1) | 486 / 29.5<br>(269 / 14.7) | 487 / 29.5<br>(269 / 14.7) | 486 / 29.5<br>(270 / 14.7) |
| `mathri_tanhf_p17` | [-π/2, π/2] | 29.4 / 4.0<br>(37.6 / 4.0) | 48.9 / 8.5<br>(96.6 / 17.4) | 49.0 / 8.5<br>(96.5 / 17.4) | 49.0 / 8.5<br>(96.5 / 17.4) |
| | All (log-uniform) | 29.8 / 4.0<br>(37.6 / 4.0) | 30.8 / 22.3<br>(71.6 / 23.9) | 30.8 / 22.3<br>(71.7 / 23.9) | 30.8 / 22.4<br>(71.5 / 23.9) |
| `mathri_tanhf_p17_x4` | [-π/2, π/2] | 31.8 / 1.3<br>(39.9 / 1.5) | 69.0 / 7.3<br>(105 / 15.0) | 69.0 / 7.2<br>(105 / 14.9) | 68.8 / 7.3<br>(105 / 15.0) |
| | All (log-uniform) | 31.8 / 1.3<br>(39.9 / 1.5) | 116 / 23.8<br>(103 / 15.3) | 115 / 23.8<br>(103 / 15.3) | 115 / 23.7<br>(103 / 15.3) |
| `mathri_tanhf_p17_x8` | [-π/2, π/2] | 53.9 / 1.4<br>(63.0 / 1.7) | 123 / 9.1<br>(176 / 15.1) | 123 / 9.1<br>(177 / 15.0) | 123 / 9.1<br>(176 / 15.1) |
| | All (log-uniform) | 53.9 / 1.4<br>(63.1 / 1.7) | 244 / 26.9<br>(174 / 14.7) | 245 / 26.8<br>(174 / 14.8) | 244 / 26.9<br>(174 / 14.7) |
| `mathri_tanhf_p17_x16` | [-π/2, π/2] | 58.4 / 1.5<br>(67.2 / 1.7) | 171 / 8.2<br>(266 / 14.7) | 171 / 8.2<br>(265 / 14.6) | 171 / 8.2<br>(266 / 14.8) |
| | All (log-uniform) | 56.6 / 1.5<br>(67.2 / 1.7) | 486 / 29.5<br>(269 / 14.6) | 486 / 29.5<br>(270 / 14.7) | 485 / 29.5<br>(270 / 14.7) |
| `mathri_tanhf_in` | [-π/2, π/2] | 95.6 / 13.3<br>(95.6 / 13.4) | 95.6 / 13.4<br>(95.6 / 13.4) | 95.5 / 13.4<br>(95.6 / 13.3) | 95.6 / 13.4<br>(95.7 / 13.3) |
| | All (log-uniform) | 31.5 / 18.5<br>(31.5 / 18.4) | 31.5 / 18.4<br>(31.5 / 18.4) | 31.4 / 18.4<br>(31.5 / 18.4) | 31.5 / 18.4<br>(31.5 / 18.4) |
| `mathri_tanhf_in_x4` | [-π/2, π/2] | 101 / 10.4<br>(101 / 10.4) | 101 / 10.4<br>(101 / 10.4) | 101 / 10.4<br>(101 / 10.5) | 101 / 10.4<br>(101 / 10.4) |
| | All (log-uniform) | 49.6 / 7.5<br>(49.6 / 7.6) | 49.5 / 7.6<br>(49.6 / 7.6) | 49.4 / 7.6<br>(49.6 / 7.6) | 49.5 / 7.6<br>(49.5 / 7.6) |
| `mathri_tanhf_in_x8` | [-π/2, π/2] | 132 / 9.8<br>(131 / 9.9) | 132 / 9.8<br>(131 / 9.9) | 132 / 9.9<br>(132 / 9.8) | 132 / 9.8<br>(132 / 9.8) |
| | All (log-uniform) | 97.6 / 7.3<br>(97.5 / 7.1) | 97.5 / 7.1<br>(97.5 / 7.2) | 97.5 / 7.1<br>(98.1 / 7.1) | 97.5 / 7.1<br>(97.7 / 7.3) |
| `mathri_tanhf_in_x16` | [-π/2, π/2] | 173 / 8.7<br>(174 / 8.9) | 173 / 8.8<br>(172 / 8.7) | 173 / 8.8<br>(172 / 8.8) | 173 / 8.8<br>(173 / 8.7) |
| | All (log-uniform) | 159 / 8.4<br>(158 / 8.4) | 159 / 8.4<br>(161 / 8.5) | 160 / 8.4<br>(159 / 8.4) | 159 / 8.4<br>(159 / 8.4) |

## Programs

The three functions share the binary64 kernel of [`expf`](expf.md) (`efKerF` in `Mathri/Exp/F32/Fn.lean`), run at `a = |x|` and at `-a`, and round once to binary32 (`Mathri/Sinh/F32/Fn.lean`). With `E⁺ ≈ e^a` and `E⁻ ≈ e^-a` the two results, each within `13·2^-55` of its exponential relatively, and `ux` the word of `x`, `ax = ux & 0x7fffffff`:

    coshf:  y = (E⁺ + E⁻)·0.5
    sinhf:  a < 1/8:   y = a + a³·(S3 + a²·(S5 + a²·(S7 + a²·S9)))      a³ as (a·a²)
            otherwise: y = (E⁺ - E⁻)·0.5
    tanhf:  y = (sinh's y)/(cosh's y)

`S3 … S9` are the binary64 values nearest to `1/6`, `1/120`, `1/5040` and `1/362880` (`Mathri/Sinh/F32/Inst.lean`); the polynomial is evaluated in binary64, and the kernel checks them (`ShPolyInst`) against rational bounds. The halving is exact, and the program for `sinhf` and `tanhf` runs the kernel of `expf` only off the polynomial. `sinhf` and `tanhf` are odd: they flip the sign of the result for a negative `x`, and `coshf` is even, so all three work on `ax` and the exceptions of `_cr` are keyed on it.

The errors, relative to the function, in units of `2^-53` (`Mathri/Sinh/F32/Kernel.lean`, `Poly.lean`):

| | kernel | bound | theorem |
|---|---|---|---|
| `coshf` | `(E⁺ + E⁻)·0.5` | 5 | `coshKer_spec`: `E⁺ + E⁻` rounds once |
| `sinhf`, `a < 1/8` | the polynomial | 2 | `shPoly_spec` in `Poly.lean`, for `2^-149 ≤ a ≤ 1/8`: the truncation after `a^9` and the roundings (`sh_horner`, `sh_outer`) |
| `sinhf`, `a ≥ 1/8` | `(E⁺ - E⁻)·0.5` | 28 | `sinhBig_spec`: `E⁺ + E⁻ ≤ 8.2·(E⁺ - E⁻)` there (`Mathri.Real.cosh_le_coth8`), which amplifies the errors of the exponentials |
| `tanhf`, `a < 10` | the quotient | 36 | `tanhKer_spec`: 28 + 5 for the operands, one rounding for the quotient (`tanh_err`) |

`sinhKer_spec` puts the two cases of `sinhf` together at 28. The exponentials are the kernel of `expf` extended past its own range: `sinhf` and `coshf` run it up to the overflow threshold below, `x/log 2` up to 130 where `expf` stops at 128 (the proofs of its reduction and scaling take `k ≤ 8320`; the programs are the same). Every kernel stays below `2^128·(1 - 2^-21)`.

The ends of the range:

| | `ax` | result |
|---|---|---|
| `sinhf` | `≥ 0x42b2d4fd` | `±∞` for a finite `x` (`|sinh x| ≥ 2^128`) and for `±∞` |
| `coshf` | `≥ 0x42b2d4fd` | `+∞` for a finite `x` and for `±∞` |
| `tanhf` | `≥ 0x41200000` (`|x| ≥ 10`) | `±1` for a finite `x` and for `±∞` (`RN(tanh x) = ±1`: `tanh_rn_one`) |

`0x42b2d4fd` is `0x1.65a9fap6`, the least binary32 whose `sinh` and `cosh` reach `2^128`, which lies above the largest finite value and half its ulp. No binary32 has `sinh` or `cosh` between `2^128 - 2^103` and `2^128` (`Mathri/Sinh/Spec.lean`). NaN gives NaN, and `sinhf` and `tanhf` return `±0` on `±0`. `ZeroOK` checks by evaluation that `±0` come back, with and without the exceptions of `_cr`.

With the kernels within `28`, `5` and `36·2^-53` of the functions, far below half an ulp, `mathri_sinhf_p0`, `mathri_coshf_p0` and `mathri_tanhf_p0` are faithful with no axiom, in every rounding mode (`sinhfFnB_faithful` and `coshfFnB_faithful` in [`Mathri/Sinh/F32/P0/Spec.lean`](../Mathri/Sinh/F32/P0/Spec.lean), `tanhfFnB_faithful` in `TanhSpec.lean`; the programs are `Mathri.Sinh.F32.Inst`). The exhaustive test `tests/exhaustive_sinf.c` checks them on all 2<sup>32</sup> words against MPFR (through the reference table of the function, `tests/reftab.h`), with the special inputs above.

These programs use no FMA. `mathri_<f>_cr` is such a program (below), so it is its own FMA-free program and gives the same bits on every target. `mathri_<f>_p0` runs them with an FMA core and another last rounding, and their FMA-free variants run them as they are ([below](#directed-rounding-modes)).

### `mathri_sinhf_p2`, `mathri_coshf_p2`, `mathri_tanhf_p3`

Faster programs in binary32 arithmetic with FMA, built on the reduction and the polynomial of [`mathri_expf_p1`](expf.md) (`Mathri/Sinh/F32/P2`, `P3`). With `a = |x|`, `t = fma(a, 1/log 2, 1.5·2^23)`, `n = t - 1.5·2^23`, `r = fma(n, LN2L, fma(n, -LN2H, a))` (`|r| ≤ 0.3466`, within `2^-26 + 126·2^-53` of `a - n·log 2`: `shRed`), and the powers of two built from the word of `t`, `hi = ±2^(n-1)` and `m = 2^-n`:

    sinhf, coshf (|x| < 87):
      w = m·m (cosh), -(m·m) (sinh)                       -- exact for n ≤ 74
      T = fma((1+w)·s, fma(s, fma(s, E6, E4), E2), fma(((1-w)·r)·s, fma(s, E5, E3), fma(1-w, r, w)))
      y = fma(T, hi, hi)                                  -- hi·(e^r + w·e^-r), s = r·r
    sinhf (|x| < 1.25):  y = fma(x·x², fma(x², fma(x², fma(x², S9, S7), S5), S3), x)
    tanhf (2^-12 ≤ |x| < 10), on z = 2|x| (t = fma(a, 2/log 2, 1.5·2^23)):
      q = fma(s, fma(s, E6, fma(r, E5, E4)), fma(r, E3, E2))
      y = ±fma(s, q, r + (1 - m)) / fma(s, q, r + (1 + m))   -- (e^ρ - 2^-n)/(e^ρ + 2^-n)
    tanhf (|x| < 2^-12):  y = x

`E2 … E6` are `mathri_expf_p1`'s coefficients, `S3 … S9` binary32 coefficients fitted to `sinh` on `[0, 1.25]`. Above the thresholds (`|x| ≥ 87` for `sinhf` and `coshf`, `|x| ≥ 10` for `tanhf`: overflow, `±∞`, NaN) and outside round-to-nearest, the programs run `mathri_<f>_p0`, whose promise is the stronger.

The bounds hold with no axiom (`Mathri.Sinh.F32.P2.GenSinh.sinhf_p2`, `GenCosh.coshf_p2`, `Mathri.Sinh.F32.P3.GenTanh.tanhf_p3`, and the `…_any` of `sinhf_p2` and `coshf_p2` in every mode; outside round-to-nearest `tanhf_p3` returns `mathri_tanhf_cr`, on its axiom):

| | path | bound | how |
|---|---|---|---|
| `sinhf_p2`, `coshf_p2` | kernel | 4 ulp | the roundings of `T` as explicit functions of `r` and `w` (`shT_spec`), the Taylor remainder of `e^r` at degree 9, the reduction; `interval` checks `≤ 2.99·2^-24` relative on seven ranges of `r` and `w` (`Bound.lean`) |
| `sinhf_p2` | polynomial | 4 ulp | `interval` against `sinh`'s Taylor polynomial of degree 13 on `[2^-12, 1.25]` (`PolySpec.lean`); below `2^-12` in closed form |
| `tanhf_p3` | quotient | 8 ulp | `N = fma(s, q, r + (1 - m))` and `D = fma(s, q, r + (1 + m))` share `s·q`, whose error (with the polynomial's and the reduction's) enters `N/D` only through `2m/(e^ρ + m)²` (`tanh_div`); `1 - 2^-n` and `1 + 2^-n` are exact up to `n = 24` and `23`. `interval` checks the total below `7·2^-24·tanh|x| + 2^-149` for `n = 0`, `1`, `2`, `3 … 23`, `24`, `25 … 29` (`Bound*.lean`) |

Exhaustively (all 2<sup>32</sup> inputs, round-to-nearest) the largest errors are 1.48 ulp (`sinhf_p2`), 1.45 ulp (`coshf_p2`) and 3.47 ulp (`tanhf_p3`).

### `mathri_coshf_p0_tab`

With FMA the scalar `mathri_coshf_p0` (`mathri_coshf_p0_tab` is the program's name) takes the reduction and the table of the `_cr` programs on `2^-7 ≤ |x| < 255/128`, `x = k/128 + r` with `|r| ≤ 2^-8` in round-to-nearest, and shortens the addition theorem to a quadratic in binary64 ([`Mathri/Sinh/F32/Quad.lean`](../Mathri/Sinh/F32/Quad.lean)):

    A, B = cosh, sinh of k/128
    y = fma(r, fma(A, r/2, B), A)        A·(1 + r²/2) + B·r

The missing term `B·r³/6` is within `2^-26·cosh x`, so the result is faithful (`quadC_spec`). Below `2^-7` it runs the polynomial of `_cr`, up to 88 the second path of `_cr`, whose error bound needs no axiom, and elsewhere (all the lanes of a vector together) and in the other rounding modes `mathri_coshf_p0` of [`Mathri/Sinh/F32/P0/Inst.lean`](../Mathri/Sinh/F32/P0/Inst.lean). The SPMD versions of the name `p0` with FMA run [a program of their own](#mathri_sinhf_p0_sel-mathri_coshf_p0_sel) on x86-64 and `_cr` on AArch64. Exhaustively the largest error is 0.647 ulp (at `0x1.fd0014p+0`).

### `mathri_sinhf_p0_sel`, `mathri_coshf_p0_sel`

The SPMD versions of `mathri_sinhf_p0` and `mathri_coshf_p0` with FMA on x86-64 run a program with no table, no branch and no call ([`Mathri/Sinh/F32/P0/SelFn.lean`](../Mathri/Sinh/F32/P0/SelFn.lean)), so that a vector whose lanes are far apart costs no more than one whose lanes are near. One reduction by `log 2`, in binary64, serves `e^x/2` and `e^-x/2`:

    s = fma(x, 1/log 2, 1.5·2^52);  n = s - 1.5·2^52;  r = fma(n, -log 2, x)       |r| ≤ 0.3467
    tp, tm = 2^(n-1), 2^(-n-1), from the word of s;  A = tp + tm,  B = tp - tm
    S = r + r³·(S3 + S5·r²)                               sinh r, within 1.43·10^-8·|r|
    C = r²·(1/2 + r²·(1/24 + C6·r²))                      cosh r - 1, within 1.3·10^-9
    y = RN(fma(A, S, fma(B, C, B)))                       2^-12 ≤ |x| < 0x1.65a9fap6

`A·S + B·C + B` is within `2^-25·|sinh x|` of `sinh x` (`sinh_ker`, [`SelKer.lean`](../Mathri/Sinh/F32/P0/SelKer.lean)), half an ulp at most, so the rounding is faithful (`sinhF_spec`, [`Sel.lean`](../Mathri/Sinh/F32/P0/Sel.lean)), with no axiom. Below `2^-12` the result is `x`; from the overflow threshold up `RN(x·2^122)`, `±∞` with the overflow flag, or NaN. All three are computed in every lane, and selects choose. In place of an `x` it does not answer the kernel takes 1: it would raise flags, or go through microcode on a subnormal. The exhaustive check finds at most 0.6994 ulp (at `0x1.fe42f4p-4`), the flags of Annex F, and the same results on 4, 8 and 16 lanes.

Exchanging `A` and `B` gives `coshf` (`coshF_spec`), from `x = 0` up, with at most 0.5693 ulp. On AArch64 the SPMD versions of both names run `_cr`.

### `mathri_tanhf_p6`, `mathri_tanhf_p17`

No exponential: one approximation of `tanh` itself on `[0, Xc]`, clamped above, in binary32 arithmetic with FMA and no branch on finite inputs (`Mathri/Sinh/F32/P6`, `P17`). With `a = |x|` and `a' = min(a, Xc)`, `s = a'·a'`:

    tanhf_p6  (Xc = 7):    y = ±(a'·P(s))/Q(s)        P = fma(s, fma(s, fma(s, P3, P2), P1), 1), Q likewise
    tanhf_p17 (Xc ≈ 2.6):  y = ±fma(a'·s, H(s), a')    H = fma(s, fma(s, fma(s, H3, H2), H1), H0)

The coefficients are binary32, fitted to `tanh` in relative error with the clamp's value counted against every `tanh t`, `t ≥ Xc` (`Coef.lean`). `±∞` and NaN go to `mathri_tanhf_p0` (a cold call), and every input outside round-to-nearest to `mathri_tanhf_cr` ([`Mathri/Sinh/F32/TanhCrAlt.lean`](../Mathri/Sinh/F32/TanhCrAlt.lean); there the promise rests on its axiom). The bounds hold with no axiom (`Mathri.Sinh.F32.P6.GenTanh.tanhf_p6`, `Mathri.Sinh.F32.P17.GenTanh.tanhf_p17`), from three parts, relative to `tanh|x|` (`Mathri.Sinh.kerTanh`):

| | rounding of the kernel | approximation | at the clamp | bound |
|---|---|---|---|---|
| `tanhf_p6` | `11·2^-24·R` (`rat_spec`, `interval` on `[0, 49]`: `Round.lean`) | `21·2^-24` | `1 - R(7)` and `R(7) - tanh 7` within it | `33·2^-24` → 64 ulp |
| `tanhf_p17` | `64·2^-24·R` (`oddPoly_spec`) | `100000·2^-24` | likewise | `100100·2^-24` → `2^17` ulp |

`interval` cannot see a relative error of `2^-20` between `a·P/Q` and `tanh a` through the cancellation, so the approximation is proved by exact polynomial arithmetic that the kernel runs (`Mathri.Sinh.Cell`, `decide +kernel`): on cells `|a - c| ≤ h` of `[1/8, Xc]`, `e^(-2a) = e^(-2c)·e^(-2t)`, with `e^(-2c)` in a rational enclosure carried from cell to cell by one product (rounded outward to `2^-64`) and `e^(-2t)` between Taylor's polynomials of degree 9 (`tay_bound`); `|R - tanh| ≤ Ka·tanh` is linear in `e^(-2a)`, so each side becomes a polynomial inequality in `t`, bounded by its quadratic part exactly and the rest by the absolute values of its coefficients (`loB`). Below `1/8` the cells are in `S = a²`, against `tanh`'s binary64 Taylor polynomial (`tanh_poly`). `tools/synth_tanhf_cells.py` runs the same checks and writes the certificates (`TCell*.lean`: 55 cells of width `1/8` for `p6`, 40 of width `1/16` for `p17`).

Exhaustively (all 2<sup>32</sup> inputs, round-to-nearest) the largest errors are 22.28 ulp (`tanhf_p6`, at `0x1.12d67cp+2`) and 97234.8 ulp (`tanhf_p17`, at `0x1.4ccccap+1`, just below the clamp; a relative error below `2^-7.4`).

## Correct rounding

With FMA, `mathri_sinhf_cr` and `mathri_coshf_cr`, scalar and SPMD, and the scalar `mathri_tanhf_cr` run kernels on tables for `2^-7 ≤ |x| < 88` (`tanhf`: `2^-12 ≤ |x| < 8`), without a division below 2 and with none at all in `tanhf`, in every rounding mode: [exptab.md](exptab.md), `Mathri.Sinh.F32.CR.GenSinh`, `GenCosh` and `GenTanh`. `sinhf` and `coshf` have a third kernel below `2^-7`, a polynomial with no table (`Mathri.Sinh.Tab.smallF`, [`SmallKer.lean`](../Mathri/Sinh/F32/CR/SmallKer.lean)), and return the rounding of `x·(1 + 2^-28)` and `1 + 2^-28` for `0 < |x| < 2^-12`. For every other input they run the programs described below ([With FMA](#with-fma)), which the SPMD versions of `tanhf` run whole, as the certified `mathri_tanhf_cr_cp`. The [timings](#timings) above are older than the tables.

`mathri_<f>_cr` is the same program with the hard cases of its TMD axiom as exceptions, keyed on the word of `|x|`. The axioms `Mathri.TMD.sinhf_tmd`, `coshf_tmd` and `tanhf_tmd` in [`Mathri/Sinh/F32/CR/TMD.lean`](../Mathri/Sinh/F32/CR/TMD.lean) take the margin `c·2^-53·|F|` around every input of the domain, with `c` = 28, 6 and 36 (the kernel bounds, `coshf`'s rounded up from 5). The domain is the words `0 … 0x42b2d4fc` for `sinhf` and `coshf`, below the overflow threshold, and `0 … 0x411fffff` for `tanhf`, below 10: the functions are odd or even, so the words of `x ≥ +0` suffice. [`tools/tmd_sinhf.c`](../tools/tmd_sinhf.c) decided them with MPFR, with `F` enclosed at 128 bits by directed roundings and an input listed exactly when `RN(lo - b)` and `RN(hi + b)` differ, and found 13, 3 and 13 hard cases. The exceptions return the listed words; `HardOK` checks only that the words are finite binary32 values (`sinhf_hard`, `coshf_hard`, `tanhf_hard`), and the axiom gives their values. The three promises are `sinhfFn_cr`, `coshfFn_cr` and `tanhfFn_cr` in `Spec.lean`, under `HypTMD`.

The axioms of `sinhf` and `coshf` are also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.sinhf_tmd_proved` and `coshf_tmd_proved` in [`Mathri/Sinh/F32/CR/TMDProof.lean`](../Mathri/Sinh/F32/CR/TMDProof.lean) have the axioms' statements and rest on Lean's standard axioms alone, and `MathriTMD.sinhf_cr` and `coshf_cr` restate the two programs with them. Below `2^-13` the proof is in closed form: `sinh x` rounds to `x` and `cosh x` to `1`, with both ends of the margin. From `2^-13` up, the inputs of each binade `x = (2^23 + J)·2^(e-23)` are a sum or difference of two geometric sequences, `F = (A·ρ^J ± B·ρ^-J)·2^(E0-150)` with `ρ = e^(2^(e-23))`; [`tools/gen_sinhf_cert.py`](../tools/gen_sinhf_cert.py) writes one region per function and binade (`Mathri.Sinh.F32.CR.Cert`), whose lanes the kernel checks against the margin 65536 at a time (`Mathri.LaneGeo.checkH` in [`Mathri/F32/LaneHyp.lean`](../Mathri/F32/LaneHyp.lean)). A flagged lane is a listed hard case, checked with no margin to round to its word, or is checked alone. The default build keeps the axioms, because the proofs cost minutes of kernel time.

The axiom of `tanhf` is proved there as well (`Mathri.TMD.tanhf_tmd_proved`, restated as `MathriTMD.tanhf_cr`). `tanh` is no sum of geometric sequences, but in a block of lanes `z = c + jh`, with `E = e^(2c)`, `p = 1/(1 + E)`, `q = 1 - p` and `X = e^(2jh) - 1 ≥ 0`, `tanh z = 1 - 2p/(1 + qX)`: a series in the powers of `X`, whose remainder after `D` terms is at most `2p·(qX)^(D+1)`. The rows of `X^n` are built once per region by doubling, as sums of nonnegative terms, and each block needs only its scalars `1 - 2p` and `2p·q^n`, from its `E`, which the check carries from block to block (`Mathri.LaneGeo.checkT` in [`Mathri/F32/LaneTanh.lean`](../Mathri/F32/LaneTanh.lean), proved sound in [`Mathri/F32/TanhReal.lean`](../Mathri/F32/TanhReal.lean)). [`tools/gen_tanhf_cert.py`](../tools/gen_tanhf_cert.py) writes one region per binade from `2^-13` to `10` (`Mathri.Sinh.F32.CR.TanhCert`), with blocks of 2<sup>13</sup> to 2<sup>16</sup> lanes and 3 to 7 powers of `X`. Below `2^-13`, `tanh x` rounds to `x`, with both ends of the margin.

The exhaustive test `tests/exhaustive_sinf_cr.c` checks each function against MPFR on all 2<sup>32</sup> words, bit for bit (`tools/check_c.py`, with `ONLY` to select the function).

## CellPoly

A second program per function, `mathri_cellpoly_<f>` in [`tools/cellpoly/generated/`](../tools/cellpoly/generated/) (the generator in `tools/cellpoly/src/funcs/sinh.rs`, see [cellpoly.md](cellpoly.md)), is correctly rounded in all six rounding modes with no rounding-mode guard and no accurate path: one binary64 kernel, then the hardware's conversion to binary32 in the caller's mode. The kernel computes `em ≈ e^z - 1` with `z = |x|` (`sinh`, `cosh`) or `2|x|` (`tanh`): `t = z·IH` exactly (`IH`, `IL`: 1/ln 2 split, `IH` with 29 bits), `k = ⌊64t⌋` by the shifter `1.5·2^46` and a correction step that is a select, `r = (t - k/64) + z·IL`, `q = r·(c1 + r·(c2 + … + r·c6))` by Horner's scheme, and `em = (M[j]·s + (s - 1)) + (M[j]·s + s)·q` with `s = 2^⌊k/64⌋` and the table `M[j] = RN(2^(j/64) - 1)`, `j = k mod 64`. Then `sinh = ±½(em + em/(em + 1))`, `cosh = ½(e + 1/e)` with `e = em + 1`, `tanh = ±em/(em + 2)`. In every mode the result is within `13·2^-52·|F(x)|` of `F(x)` (`6·2^-52` for `cosh`; `hcpSinhKer`, `hcpCoshKer`, `hcpTanhKer` in `KerSpec.lean`), and the polynomial within `2^-50` relative of `2^r - 1` (`2^-59` absolute below `2^-12`), which `interval` checks on the coefficients.

- Below `2^-12`: `x·(1 + 2^-28)` (`sinh`), `x·(1 - 2^-28)` (`tanh`), both exact in binary64, and `1 + 2^-28` for `cosh` (`1` at `±0`): strictly inside the cell of the result.
- From the overflow threshold `0x42b2d4fd` up, `±2^200` (`sinh`, `cosh`); from `10` up, `±(1 - 2^-27)` (`tanh`); `±∞` and NaN as IEEE 754 requires.

The axioms `Mathri.TMD.sinhf_cell`, `coshf_cell` and `tanhf_cell` ([`Mathri/Sinh/F32/CR/CellPoly/TMD.lean`](../Mathri/Sinh/F32/CR/CellPoly/TMD.lean), [`tools/tmd_sinhf_cell.c`](../tools/tmd_sinhf_cell.c) `<f> 1 48`) state, for every positive input from `2^-12` to the limits above, that the cell of `F(x)` on the 25-bit grid (binary32 values and midpoints) holds every real within `2^-48·F(x)`, except for 30, 28 and 24 listed inputs. The listed inputs and their negatives are evaluated in all six modes by the kernel (`float_decide`): the kernel's result must round like a binary64 strictly inside the cell. That holds for all but two inputs, `±0x3a1285ff` for `sinhf`, which the program returns from a table of exceptions (a perfect hash); `coshf` and `tanhf` have none. The generator's own criterion is stricter than the axiom and leaves 2, 30 and 26 hard inputs, all of them listed.

| | sinhf | coshf | tanhf |
|---|---|---|---|
| exceptions | 2 | 0 | 0 |
| listed (positive) | 30 | 28 | 24 |
| largest error of the polynomial against 2<sup>r</sup> - 1 | 2<sup>-57.0</sup> | 2<sup>-56.9</sup> | 2<sup>-56.9</sup> |

The proof is under [`Mathri/Sinh/F32/CR/CellPoly/`](../Mathri/Sinh/F32/CR/CellPoly/): the IR and its model (`Fn.lean`, `hcpFn_runM`), the reduction (`Red`, `RedReal`), the polynomial (`Horner`, `Poly`, `Q`), the table (`Tab`), `em` (`Em`), the finishes (`Finish`), the kernel (`Ker`, `KerSpec`), the checks of listed inputs and exceptions (`Check`), the small and large inputs (`Tiny`, `Spec`), the main path (`Main`), and round-to-nearest (`Nearest`). [`tools/gen_sinhf_cr.py`](../tools/gen_sinhf_cr.py) (and `gen_coshf_cr.py`, `gen_tanhf_cr.py`) writes the instances `GenSinh`, `GenCosh` and `GenTanh`, whose `spec (m : Mode) : <F>Spec32RM m (fn.runM m)` holds in every mode under the function's axiom alone, and whose `cr` derives the family's round-to-nearest promise from it.

The exhaustive test `tests/exhaustive_cellpoly.c` (RN, RD, RU, RZ, all 2<sup>32</sup> words, against `build/reftab`) finds no wrong result for any of the three.

#### With FMA

With FMA the polynomial takes two FMAs per step pair (`hcpPolyFM`, chosen by `HCPWords.fma`), with the rest of the kernel unchanged:

    r2 = r·r,  Q = fma(r2, fma(r2, c6, fma(r, c5, c4)), fma(r, c3, c2)),  q = r·fma(r, Q, c1)

`Q` is within `0.6·2^-52` of its value absolutely, so `fma(r, Q, c1) ≥ 1/2` is within `(9/8)·2^-52` relatively and `q` within `(9/4)·2^-52`, the bound of Horner's scheme without FMA (`hcpPolyFM_err` in [`HornerF.lean`](../Mathri/Sinh/F32/CR/CellPoly/HornerF.lean), `hcpPolyM_err` for either), so the rest of the proof serves both. `tools/gen_sinhf_cr.py --fma` writes `GenSinhFma`, `GenCoshFma` and `GenTanhFma`: the same words, listed inputs and exceptions (the kernel gives the same results on the listed inputs in every mode). The kernel saves 10 to 14 cycles of latency on the M4 (a cheaper dependency chain: a full Estrin form saved 3 more but exceeds the `(9/4)·2^-52` that the proof downstream takes).

On the M4 (latency / throughput in cycles, the C built with `-O2 -ffp-contract=off`, `|x| ≤ 89`, `|x| ≤ 10` for `tanhf`, the minimum of two alternating runs), the same in all four modes:

| | CellPoly | `_cr` RN | `_cr` RD, RU, RZ | libm |
|---|---|---|---|---|
| sinhf | 88 / 14.0 | 74 / 14.5 | 210–225 / 212–230 | 48 / 8.5 |
| coshf | 86 / 12.2 | 64 / 13.7 | 206–212 / 203–212 | 46 / 8.6 |
| tanhf | 83 / 12.8 | 85 / 16.0 | 215–237 / 222–239 | 59 / 10.6 |

Built with `-frounding-math`, clang turns the select of the reduction's correction into a branch, which round-to-nearest mispredicts: 31 cycles per element. The IR names both arms of that correction (`hcpKerIR`), so that the printer writes `?:` rather than `if`/`else`; on Zen 5 with GCC 15 this changed no timing.

### Every rounding mode

The CellPoly program is slower than `mathri_<f>_cr` in round-to-nearest, so both are kept: `Mathri.Sinh.F32.CR.CellPoly.Inst.{sinhf,coshf,tanhf}_fn` runs the table program `_cr` of [Correct rounding](#correct-rounding) in round-to-nearest-even and the CellPoly program in the other modes, as one MathriIR program (`Mathri.F32.dualFn`, [`Mathri/F32/Dual.lean`](../Mathri/F32/Dual.lean)). It tests the mode by arithmetic, as [`sinpif`](pif.md#every-rounding-mode) does: `(opq(1) + 2^-53) + 1.5·2^-53` is `1 + 2^-52` exactly to nearest-even (`rneIR_evalM`). The theorems `{sinhf,coshf,tanhf}_spec (m : Mode) : <F>Spec32RM m (fn.runM m)` rest on `Mathri.TMD.<f>_tmd` (round-to-nearest, through `<f>Spec32RM_of_CR` in [`Mathri/Sinh/F32/CR/CellPoly/Dual.lean`](../Mathri/Sinh/F32/CR/CellPoly/Dual.lean)) and `Mathri.TMD.<f>_cell`.

On Zen 5 (GCC 15, `-O2 -march=native -ffp-contract=off`, `-frounding-math` for the directed modes; `tests/bench_table.c`, `|x| ≤ π/2`; ns, latency / throughput per element; the minimum of 6 runs in round-to-nearest and 3 in the other modes, alternating, over two link orders), the scalar programs:

| | `_cr` RN | dual RN | `_cr` RD, RU, RZ | dual RD, RU, RZ |
|---|---|---|---|---|
| sinhf | 14.8 / 4.20 | 14.8 / 4.12 | 22.1–22.4 / 22.2–22.4 | 17.1–17.4 / 4.71–4.98 |
| coshf | 13.3 / 3.89 | 13.2 / 3.75 | 21.9–22.1 / 22.1–22.2 | 16.6–17.0 / 3.10–3.34 |
| tanhf | 17.3 / 4.60 | 17.3 / 4.54 | 24.6–24.8 / 22.6–23.0 | 16.0–16.4 / 4.85–5.09 |

The SPMD versions of the dual program run the same choice (the mode is the same in every lane, so one arm runs). In round-to-nearest they lose to `_cr`'s, while the CellPoly program alone beats both (throughput per element, `_cr` / dual / CellPoly alone):

| | x4 | x8 | x16 |
|---|---|---|---|
| sinhf | 2.85 / 3.06 / 2.16 | 2.10 / 2.39 / 1.23 | 1.56 / 1.66 / 1.21 |
| coshf | 1.73 / 1.73 / 1.71 | 1.09 / 1.20 / 0.92 | 1.09 / 1.14 / 1.01 |
| tanhf | 2.47 / 2.68 / 1.84 | 1.67 / 1.94 / 0.99 | 1.33 / 1.43 / 1.05 |

In the directed modes the dual's SPMD versions take 2.3, 1.35 and 1.26 ns per element for `sinhf` (x4, x8, x16) against 8.2, 5.0 and 3.9–6.5 for `_cr`'s, which run `mathri_<f>_in`.

So without FMA `mathri_<f>_cr` runs the dual program, and its SPMD versions run the CellPoly program alone, in every mode, with no guard either (`Mathri.Registry.crModes32NoFma`, `crModes32SpmdNoFma`; theorems `Mathri.Sinh.F32.CR.CellPoly.Gen{Sinh,Cosh,Tanh}.spec`, on `Mathri.TMD.<f>_cell` alone). With FMA the CellPoly kernel [with FMA](#with-fma) is as fast as the table program in round-to-nearest for `sinhf` and faster for `tanhf`, so `mathri_sinhf_cr` and `mathri_tanhf_cr` run it alone, scalar and SPMD, in every mode (`GenSinhFma`, `GenTanhFma`, on the cell axiom alone; `Mathri.Registry.crModes32`). `mathri_coshf_cr` keeps the dual program with the CellPoly kernel with FMA in the other modes (`Mathri.Sinh.F32.CR.CellPoly.InstFma.coshf_fn`), and its SPMD versions run `GenCoshFma` alone. All the programs round correctly in round-to-nearest, so the scalar and SPMD versions return the same results.

## Interval version

`mathri_sinhf_in`, `mathri_coshf_in` and `mathri_tanhf_in` return strict enclosures `[lo, hi]` of their functions in every rounding mode (`SinhSpec32In`, `CoshSpec32In`, `TanhSpec32In` in `Mathri/Sinh/Spec.lean`; theorems `Mathri.Sinh.F32.IN.Inst.{S,C,T}.spec` in [`Mathri/Sinh/F32/IN/Inst.lean`](../Mathri/Sinh/F32/IN/Inst.lean)), with no rounding-mode guard (`Mathri.Registry.anyModesIn`).

With FMA, `mathri_sinhf_in` and `mathri_coshf_in` ([`Mathri/Sinh/F32/IN/GenSinh.lean`](../Mathri/Sinh/F32/IN/GenSinh.lean), `GenCosh.lean`) run in round-to-nearest-even the two table kernels of the `_cr` programs ([Correct rounding](#correct-rounding)), whose errors, at most `13·2^-52` relatively, are proved with no axiom, and the binary32 neighbour test ([`Mathri/F32/NbrFast.lean`](../Mathri/F32/NbrFast.lean), [optimizing.md](optimizing.md)): with `w` half a binary32 unit of the kernel value `y`, less `17·2^-27` of it, the ends are the binary32 `y - w` and `y + w` when they are adjacent in one binade. The test rejects about one input in `2^23`; those, the inputs outside `2^-7 ≤ |x| < 88` and the other rounding modes run the FMA-free program below. In a vector a kernel takes a constant in place of the lanes outside its range, since a subnormal binary32 converts to binary64 through microcode on x86. The same program for `tanhf`, `GenTanh.lean`, is proved but run by no public name: it is faster in scalar code and slower in vectors than `mathri_tanhf_in`, and an interval version has one program for both.

Without FMA, `mathri_sinhf_in` and `mathri_coshf_in` test the mode once (`Mathri.F32.dualInFn`) and run one of two whole programs. In round-to-nearest-even they run the earlier programs of [`Mathri/Sinh/F32/IN/InstRN.lean`](../Mathri/Sinh/F32/IN/InstRN.lean), where they are faster (theorems `Mathri.Sinh.sinhInFn_spec`, `coshInFn_spec` in [`Mathri/Sinh/F32/IN/Spec.lean`](../Mathri/Sinh/F32/IN/Spec.lean)): the binary64 kernels of the table `mathri_<f>_cr` without the final rounding, run on `|x|` (and negated for a negative `x` in the odd `sinh`), inside the interval shell of [`mathri_sinf_in`](sinf.md#interval-version) (`absInShell`, [`Mathri/Sinh/F32/IN/Fn.lean`](../Mathri/Sinh/F32/IN/Fn.lean)). Below 2<sup>-12</sup> the ends need no kernel ([`Mathri/Real/HypTiny.lean`](../Mathri/Real/HypTiny.lean)):

- `sinh x` lies strictly between `x` and its neighbour away from zero (`x < sinh x ≤ x + x³/2` for `x > 0`);
- `cosh x` lies strictly between `1` and its successor (`1 < cosh x < 1 + 2^-23` for `x ≠ 0`).

`±0` gives `[x, x]` for `sinh` and `[1, 1]` for `cosh`. Where `|sinh x|` or `cosh x` reach 2<sup>128</sup> (from the word `0x42b2d4fd` up), the ends are the largest finite binary32 and `+∞`, negated and swapped for a negative `x` in `sinh`. `±∞` give `[x, x]` and `[+∞, +∞]`.

The strict axioms of these programs, `Mathri.TMD.sinhf_in_tmd` and `coshf_in_tmd` ([`Mathri/Sinh/F32/IN/TMD.lean`](../Mathri/Sinh/F32/IN/TMD.lean), `tools/tmd_sinhf.c <f> in`), take the margins of the `_cr` axioms (28 and 6 times 2<sup>-53</sup>·|F|) plus 2<sup>-150</sup>, on the words from 2<sup>-12</sup> up to the main paths' limits. They list 14 and 3 positive hard inputs with their ends, which the programs take as exceptions for both signs. The 2<sup>-150</sup> keeps `+0` out of reach of the kernels' values (`kerMain`), and `sinh x` is nonzero on a nonzero `x`.

In the other modes, and for `mathri_tanhf_in` in every mode, they run the [CellPoly](#cellpoly) kernel of `mathri_<f>_cr` in an interval shell ([`Mathri/Sinh/F32/IN/CellFn.lean`](../Mathri/Sinh/F32/IN/CellFn.lean), `CellMain.lean`, `CellSpec.lean`), under the axioms of `_cr` alone (`Mathri.TMD.sinhf_cell`, `coshf_cell`, `tanhf_cell`): the kernel's binary64 lies strictly inside the cell of `f(x)`, and its binary32 ends in the caller's mode come from one comparison and two selects (`Mathri.F32.tail2IR`). The exceptions of `_cr`, and for `cosh` the inputs `_cr` evaluates whose kernel result lies outside the cell, are listed with a binary64 inside the cell.

## Directed rounding modes

`mathri_sinhf_p0`, `mathri_coshf_p0`, `mathri_tanhf_p0` and their SPMD versions have no rounding-mode guard, with FMA or without. `mathri_tanhf_p0` with FMA and without, and `mathri_sinhf_p0` and `mathri_coshf_p0` without FMA, run the faster programs of [Without FMA](#without-fma) (which need no FMA and beat the FMA table programs in round-to-nearest), proved in round-to-nearest, and outside it the table programs `mathri_<f>_p0_any` (`MATHRI_RM_ALT`). With FMA these are faithful in every rounding mode (theorems `Mathri.Sinh.F32.P0.Inst.{sinhf,tanhf}_p0_any`, listed in `Mathri.Registry.anyModes32`; proofs in `Mathri/Sinh/F32/AnyMode/` and `Mathri/Sinh/F32/P0/`; the entries `Mathri.Sinh.F32.P0.Gen{Sinh,Cosh}Sel.any` and `Mathri.Registry.tanhf_p0_rn_any` of `altModes32`); without FMA they are FMA-free (`…_p0NoFma`, faithful in every mode by `…_p0NoFma_any`, in `anyModes32NoFma`). With FMA `mathri_coshf_p0` is the table program itself, faithful in every mode (`Mathri.Sinh.F32.P0.Inst.coshf_p0_any`): the call outside round-to-nearest cost its SPMD versions 12–14% of latency there (the x8 argument passes through memory), against 9–10% for `sinhf` and `tanhf`. With FMA the exponentials run the kernel of `mathri_expf_p0` (`Mathri.Exp.efKerFmaM`, [expf.md](expf.md#directed-rounding-modes)), and the polynomial below 1/8 runs Horner's scheme in `a²` one FMA per step, with its last step one FMA:

    a2 = a·a,  q = fma(a2, fma(a2, fma(a2, S9, S7), S5), S3),  y = fma(a·a2, q, a)

The FMA-free variants run the kernels of `mathri_<f>_cr`. Each binary64 operation rounds in the caller's mode and is bounded by twice its round-to-nearest error; the kernels take the exponential and the polynomial as parameters (`sinhKerGM`, `coshKerGM`, `tanhKerGM`), so one proof covers both. In any mode the kernel of `cosh` is within `2^-44·cosh a` and that of `sinh` within `2^-41·sinh a` (`2^-51` on the polynomial below 1/8, `shPolyFmaM_spec` with FMA). `tanh`, their quotient, is within `2^-34·tanh a`, with the division bounded by `Mathri.F64.divM_err` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean)). The last rounding, to binary32, is `Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)). The rounding on the words raises underflow on a subnormal result, but in round-to-nearest the binary64 value there is often `x` itself, whose conversion is exact, so `sinhf` and `tanhf` raise it on the rounded result (`oddIRB`; Annex F requires it). Round-to-nearest results stay faithful, but with FMA they may differ from those of before.

On the M4, with the rounding on the words in every mode and without FMA, in round-to-nearest:
- `sinhf`: 17.1 / 3.7 with the guard, 17.6 / 3.6 without.
- `coshf`: 14.4 / 3.0 with the guard, 17.3 / 3.3 without.
- `tanhf`: 19.3 / 4.0 with the guard, 20.0 / 4.2 without.
- The x16 versions lose about 0.5 ns per element.

In round-down the three scalar functions were 17.5 / 3.7, 17.1 / 3.4 and 20.1 / 4.0, where the guard's mode switch cost 35.1 / 35.6, 33.2 / 34.3 and 37.6 / 38.6.

`mathri_<f>_cr` and its SPMD versions have no guard: outside round-to-nearest-even the scalar program runs the CellPoly program, and the SPMD versions run it in every mode ([Every rounding mode](#every-rounding-mode)). The M4 timings of [Timings](#timings) in RD, RU and RZ, and those of the SPMD versions in RN, are of the previous programs, which returned the end of `mathri_<f>_in` that the mode selects behind a mode switch.

## Without FMA

The FMA-free table variants above evaluate two exponentials with a table each; they serve only the directed modes. `Mathri.Sinh.F32.P0.NoFma.Inst.{sinhf,coshf,tanhf}_p0`, the FMA-free `mathri_<f>_p0`, ([`Mathri/Sinh/F32/P0/NoFma/`](../Mathri/Sinh/F32/P0/NoFma/)) reduce `a = |x|` once, with no table, and take `sinh` and `cosh` of the reduced argument from two short polynomials, all in binary64 without FMA:

    t = a·INV + 1.5·2^52,  n = t - 1.5·2^52,  r = a - n·LN2          INV ≈ 1/log 2, LN2 ≈ log 2
    hi = 2^(n-1),  lo = 2^(-n-1)                                       from the low word of t
    A = hi - lo,  B = hi + lo                                          ≈ sinh(n·log 2), cosh(n·log 2)
    s = r·r,  s2 = s·s
    C = (1 + s·C2) + s2·(C4 + s·C6)                                    ≈ cosh r
    S = r + (r·s)·((S3 + s·S5) + s2·S7)                                ≈ sinh r
    sinhf: A·C + B·S     coshf: B·C + A·S     tanhf: (A·C + B·S)/(B·C + A·S)

`|r| ≤ 0.3467`; the coefficients are fitted on that interval (`Fn.lean`). `hi` and `lo` are the words `(n + 1022)·2^52` and `(1022 - n)·2^52`, normal for `n ≤ 130`. At `n = 0`, `A = 0` and `B = 1` exactly and `r = a`, so `sinhf` returns `S`, the odd polynomial on `a` itself: no cancellation near 0.

The error budget, relative unless marked (`Red.lean`, `PolyR.lean`, `Poly.lean`, `Err.lean`, `Kernel.lean`, `TanhKernel.lean`):

| step | bound | theorem |
|---|---|---|
| reduction: `r` against `ρ = a - n·log 2` | `2^-44` absolute, `|ρ| ≤ 0.3466` | `nfRed` (shifter step `Mathri.Exp.ef64_s`) |
| `C`'s polynomial against `cosh r` | `2^-32 + 2^-46` absolute | `nfCR_spec`: `interval` on the polynomial against Taylor's to degree 10, and Taylor's remainder |
| `S`'s polynomial against `sinh r` | `(2^-35 + 2^-40)·|r|` | `nfSR_spec`, the same to degree 9 |
| roundings of `C`, `S` | `2^-51`; `|r|/2^52 + 2^-196` | `nfCP_spec`, `nfSP_spec` |
| `C`, `S` against `cosh ρ`, `sinh ρ` | `2^-31`, `2^-35` absolute | `nfCS` (`nf_lip`: `cosh`, `sinh` move by `2^-42` over `2^-44`) |
| `X·C + Y·S` against `Xt·cosh ρ + Yt·sinh ρ` | `Xt/2^31 + Yt/2^35 + 2^n/2^48` | `nf_comb`, with `sinh a = sinh(n log 2)·cosh ρ + cosh(n log 2)·sinh ρ` (`nf_ident`) |
| `sinhf`'s kernel | `2^-28` (`n ≥ 1`: `sinh a ≥ 2^n/8`; `n = 0`: `2^-34`) | `nfSinhA_spec` |
| `coshf`'s kernel | `2^-29` (`cosh a ≥ 0.3·2^n`) | `nfCoshA_spec` |
| `tanhf`'s quotient, rounded | `2^-26` | `nfTanhA_spec` |

All three are below `2^-26`, so the shells of `Mathri/Sinh/F32/Spec.lean` round them faithfully (`sinhfG_faithful`, `coshfG_faithful`, `tanhfG_faithful`), with no axiom. The proofs are of round-to-nearest only: in a directed mode the shifter's `t - 1.5·2^52` is no longer the integer `n` (in round-up, for a small `a`), so the programs take `MATHRI_RM_ALT` to the faithful-in-every-mode table variants above ([Directed rounding modes](#directed-rounding-modes)). The C, emitted with these programs as the FMA-free variants of `p0` and built with `-DMATHRI_NO_FMA`, passes `tools/check_c.py` (`NOFMA=1`): all 2<sup>32</sup> words within 1 ulp of MPFR, the SPMD versions identical to the scalar ones, the flags, the guard, and no FMA instruction.

On an AMD Zen 5 (x86-64, AVX-512), `tests/bench_table.c`, latency / throughput in ns, round-to-nearest, the minimum of six alternating runs on a loaded machine (`p0` with the guard, `MATHRI_RM_ENTRY`):

| Function | this program (no FMA) | the table variants (no FMA) | `p2`/`p3` with FMA | libm |
|---|---|---|---|---|
| `sinhf` | 13.5 / 3.06 | 16.6 / 5.37 | 8.05 / 2.88 (`p2`) | 23.7 / 9.10 |
| `sinhf_x16` | 19.4 / 0.49 | 35.0 / 1.50 | 15.3 / 0.29 | |
| `coshf` | 11.8 / 2.94 | 14.6 / 4.30 | 10.7 / 2.08 (`p2`) | 22.9 / 8.70 |
| `coshf_x16` | 19.2 / 0.48 | 29.5 / 1.23 | 14.1 / 0.21 | |
| `tanhf` | 16.7 / 3.75 | 19.0 / 5.34 | 12.2 / 4.80 (`p3`) | 23.5 / 11.1 |
| `tanhf_x16` | 22.5 / 0.56 | 33.7 / 1.36 | 16.6 / 0.34 | |


### `coshf_p2` without FMA

`Mathri.Sinh.F32.P2.NoFma.GenCosh.coshf_p2` is `coshf_p2` in binary32 without FMA ([`Mathri/Sinh/F32/P2/NoFma/`](../Mathri/Sinh/F32/P2/NoFma/)). `t = a·(1/log 2) + 1.5·2^23` is a product and a sum, `r = (a - n·LN2H) - n·LN2L` with `LN2H` of 15 bits, so that `a - n·LN2H` is exact (`shRedN`: `r` within `2^-26 + 2^-35` of `a - n·log 2`), and the result is `(1 + T)·hi`, whose product by the power of two is exact (`shn_final`). In `T`, `fma(1-w, r, w)` becomes `(w - w·r) + r`: `r` is then added without the rounding of `1 - w`, which keeps the rounding errors (`shTn_spec`) under the FMA kernel's bound `2.99·2^-24`, so `interval` checks certificates of the same shape on the same four ranges of `cosh` (`NoFma/Bound.lean`). It is within 4 ulp with no axiom, in round-to-nearest; the inputs `|x| ≥ 87` take the FMA-free `mathri_coshf_p0`, and the directed modes go through the program's guard (`MATHRI_RM_ALT`). There is no FMA-free `sinhf_p2`: the two paths below 87 both run in the SPMD versions, and at `x4` a prototype was slower than `mathri_sinhf_p0`.

### `tanhf_p6`, `tanhf_p17` without FMA

`Mathri.Sinh.F32.P{6,17}.NoFma.GenTanh` run the FMA programs' coefficients and clamps with a product and a sum for each FMA ([`Mathri/Sinh/F32/NoFma/`](../Mathri/Sinh/F32/NoFma/): `hornerM`, `oddPolyM`, `ratM`, with their rounding errors as real functions of `S = a²`, as `oddPoly_spec` and `rat_spec` for the FMA steps). Only the rounding certificates are new (`P6/NoFma/Round.lean`, `P17/NoFma/Round.lean`, by `interval`):

| | kernel against its model | total | promise |
|---|---|---|---|
| `tanhf_p6` | `14·2^-24·R` (`11` with FMA) | `36·2^-24` (tail `t6m_tail`) | 64 ulp |
| `tanhf_p17` | `64·2^-24·R`, the FMA allowance | `100100·2^-24` (FMA's tail) | `2^17` ulp |

The approximation proofs (the cells) are the FMA programs'. Both take the FMA-free table variant `tanhf_p0NoFma` (`mathri_tanhf_p0_any`) on infinities and NaN and, outside round-to-nearest, through `tanhf_alt` (`tanhf_p6_any`, `tanhf_p17_any`, entries of `Mathri.Registry.altModes32NoFma`). Exhaustively without FMA the largest errors are 23.5 ulp (`p6`, at `0x1.a4040ep+2`) and 97232 ulp (`p17`, at `0x1.4ccccap+1`).

On an AMD Zen 5, `tests/bench_table.c`, latency / throughput in ns, the minimum of six alternating runs on a loaded machine (most cells varied by more than 15% between runs); before these programs, the names ran `mathri_tanhf_p0` without FMA:

| Function | without FMA | with FMA | `tanhf_p0` without FMA | libm |
|---|---|---|---|---|
| `tanhf_p6` | 9.66 / 4.18 | 9.00 / 4.33 | 17.6 / 4.97 | 22.2 / 10.0 |
| `tanhf_p6_x16` | 14.6 / 0.17 | 14.0 / 0.16 | 30.6 / 1.24 | |
| `tanhf_p17` | 8.54 / 4.12 | 8.01 / 4.15 | | |
| `tanhf_p17_x16` | 13.4 / 0.14 | 12.2 / 0.14 | | |