# `mathri_asinhf_*`, `mathri_acoshf_*`, `mathri_atanhf_*`: binary32 inverse hyperbolic functions

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `asinhf` | [-π/2, π/2] | 48.2 / 11.0 | 48.4 / 11.0 | 48.4 / 11.0 | 48.4 / 11.0 |
| | All (log-uniform) | 46.4 / 22.1 | 46.3 / 22.1 | 46.2 / 22.2 | 46.1 / 22.1 |
| glibc `asinhf` | [-π/2, π/2] | 126 / 53.4 | 126 / 53.4 | 126 / 53.6 | 126 / 53.8 |
| | All (log-uniform) | 50.2 / 24.2 | 50.3 / 24.2 | 50.3 / 24.2 | 50.2 / 24.2 |
| musl `asinhf` | [-π/2, π/2] | 109 / 28.2 | 109 / 27.6 | 109 / 27.6 | 109 / 27.7 |
| | All (log-uniform) | 57.3 / 24.5 | 57.2 / 23.6 | 57.6 / 23.6 | 57.5 / 23.5 |
| LLVM-libc `asinhf` | [-π/2, π/2] | 65.9 / 12.9 | 66.0 / 12.8 | 66.0 / 12.9 | 66.0 / 12.9 |
| | All (log-uniform) | 59.8 / 31.7 | 59.6 / 31.9 | 59.6 / 31.9 | 59.6 / 31.8 |
| CORE-MATH `asinhf` | [-π/2, π/2] | 65.0 / 11.2 | 64.7 / 11.2 | 64.7 / 11.2 | 64.7 / 11.2 |
| | All (log-uniform) | 52.4 / 19.1 | 52.3 / 19.0 | 52.4 / 18.9 | 52.3 / 19.0 |
| `mathri_asinhf_cr` | [-π/2, π/2] | 49.8 / 7.3<br>(99.1 / 14.4) | 49.8 / 7.2<br>(99.1 / 14.2) | 49.8 / 7.2<br>(99.1 / 14.2) | 49.8 / 7.2<br>(99.1 / 14.2) |
| | All (log-uniform) | 72.0 / 22.4<br>(75.2 / 20.0) | 72.0 / 22.3<br>(75.3 / 19.8) | 71.9 / 22.3<br>(75.2 / 19.7) | 72.0 / 22.2<br>(75.3 / 19.9) |
| `mathri_asinhf_cr_x4` | [-π/2, π/2] | 111 / 10.5<br>(119 / 11.6) | 111 / 10.5<br>(117 / 11.6) | 111 / 10.5<br>(118 / 11.6) | 112 / 10.5<br>(118 / 11.6) |
| | All (log-uniform) | 108 / 10.2<br>(114 / 11.3) | 108 / 10.2<br>(114 / 11.3) | 108 / 10.2<br>(114 / 11.3) | 108 / 10.2<br>(114 / 11.3) |
| `mathri_asinhf_cr_x8` | [-π/2, π/2] | 140 / 9.6<br>(151 / 10.9) | 140 / 9.7<br>(151 / 10.9) | 141 / 9.7<br>(151 / 10.9) | 140 / 9.7<br>(153 / 11.3) |
| | All (log-uniform) | 140 / 9.6<br>(151 / 10.9) | 139 / 9.7<br>(151 / 10.9) | 140 / 9.7<br>(151 / 10.9) | 139 / 9.7<br>(151 / 10.9) |
| `mathri_asinhf_cr_x16` | [-π/2, π/2] | 178 / 9.7<br>(187 / 9.8) | 178 / 9.6<br>(187 / 9.7) | 178 / 9.6<br>(187 / 9.7) | 179 / 9.6<br>(188 / 9.7) |
| | All (log-uniform) | 178 / 9.8<br>(188 / 9.8) | 179 / 9.7<br>(189 / 9.7) | 180 / 9.7<br>(188 / 9.6) | 180 / 9.7<br>(188 / 9.7) |
| `mathri_asinhf_p0` | [-π/2, π/2] | 63.0 / 7.0<br>(72.2 / 8.7) | 75.6 / 7.3<br>(85.0 / 9.3) | 75.6 / 7.4<br>(84.9 / 9.3) | 75.6 / 7.3<br>(85.0 / 9.3) |
| | All (log-uniform) | 53.6 / 18.2<br>(58.4 / 18.0) | 60.8 / 18.5<br>(67.4 / 18.9) | 60.7 / 18.4<br>(67.4 / 18.9) | 60.8 / 18.6<br>(67.4 / 18.7) |
| `mathri_asinhf_p0_x4` | [-π/2, π/2] | 84.5 / 6.8<br>(94.9 / 8.0) | 98.5 / 9.8<br>(108 / 11.0) | 98.5 / 9.8<br>(108 / 11.0) | 98.6 / 9.8<br>(108 / 11.0) |
| | All (log-uniform) | 82.7 / 6.9<br>(93.1 / 8.1) | 95.5 / 9.7<br>(106 / 10.9) | 95.6 / 9.7<br>(106 / 10.9) | 95.7 / 9.7<br>(106 / 10.9) |
| `mathri_asinhf_p0_x8` | [-π/2, π/2] | 109 / 6.6<br>(122 / 7.8) | 133 / 9.1<br>(146 / 10.2) | 133 / 9.1<br>(145 / 10.2) | 133 / 9.1<br>(146 / 10.2) |
| | All (log-uniform) | 108 / 6.6<br>(121 / 7.8) | 133 / 9.1<br>(145 / 10.1) | 132 / 9.1<br>(145 / 10.2) | 132 / 9.1<br>(145 / 10.2) |
| `mathri_asinhf_p0_x16` | [-π/2, π/2] | 130 / 6.1<br>(146 / 7.1) | 164 / 8.4<br>(180 / 9.3) | 164 / 8.4<br>(180 / 9.3) | 164 / 8.4<br>(180 / 9.3) |
| | All (log-uniform) | 130 / 6.1<br>(147 / 7.1) | 164 / 8.4<br>(181 / 9.3) | 164 / 8.4<br>(181 / 9.3) | 164 / 8.4<br>(182 / 9.3) |
| `mathri_asinhf_p3_x4` | [-π/2, π/2] | 64.6 / 3.0<br>(—) | 98.2 / 9.8<br>(—) | 98.1 / 9.8<br>(—) | 98.1 / 9.8<br>(—) |
| | All (log-uniform) | 90.9 / 11.3<br>(—) | 95.8 / 9.7<br>(—) | 95.8 / 9.7<br>(—) | 95.8 / 9.7<br>(—) |
| `mathri_asinhf_p3_x8` | [-π/2, π/2] | 88.5 / 3.2<br>(—) | 148 / 9.5<br>(—) | 148 / 9.5<br>(—) | 148 / 9.5<br>(—) |
| | All (log-uniform) | 118 / 9.5<br>(—) | 147 / 9.5<br>(—) | 148 / 9.5<br>(—) | 148 / 9.5<br>(—) |
| `mathri_asinhf_p3_x16` | [-π/2, π/2] | 91.5 / 3.0<br>(—) | 178 / 8.8<br>(—) | 178 / 8.8<br>(—) | 178 / 8.8<br>(—) |
| | All (log-uniform) | 173 / 9.3<br>(—) | 178 / 8.8<br>(—) | 178 / 8.8<br>(—) | 178 / 8.8<br>(—) |
| `mathri_asinhf_p6_x4` | [-π/2, π/2] | 64.8 / 3.3<br>(86.6 / 4.6) | 98.1 / 9.8<br>(108 / 11.0) | 98.1 / 9.8<br>(108 / 11.0) | 98.1 / 9.8<br>(108 / 11.0) |
| | All (log-uniform) | 66.4 / 4.7<br>(87.3 / 5.7) | 95.9 / 9.7<br>(105 / 10.9) | 95.8 / 9.7<br>(105 / 10.9) | 95.7 / 9.7<br>(105 / 10.9) |
| `mathri_asinhf_p6_x8` | [-π/2, π/2] | 90.2 / 3.6<br>(113 / 5.1) | 148 / 9.4<br>(161 / 10.7) | 148 / 9.5<br>(161 / 10.6) | 148 / 9.4<br>(161 / 10.6) |
| | All (log-uniform) | 91.8 / 4.3<br>(115 / 5.5) | 148 / 9.5<br>(161 / 10.7) | 148 / 9.5<br>(160 / 10.7) | 147 / 9.5<br>(160 / 10.7) |
| `mathri_asinhf_p6_x16` | [-π/2, π/2] | 96.5 / 3.8<br>(119 / 5.1) | 178 / 8.8<br>(196 / 10.2) | 178 / 8.9<br>(197 / 10.2) | 177 / 8.8<br>(196 / 10.0) |
| | All (log-uniform) | 95.8 / 4.0<br>(120 / 5.5) | 178 / 8.8<br>(196 / 10.2) | 178 / 8.8<br>(197 / 10.2) | 178 / 8.9<br>(196 / 10.2) |
| `mathri_asinhf_p16_x4` | [-π/2, π/2] | 52.4 / 2.3<br>(61.1 / 2.7) | 98.1 / 9.8<br>(108 / 11.0) | 98.1 / 9.8<br>(108 / 11.0) | 98.1 / 9.8<br>(108 / 11.0) |
| | All (log-uniform) | 54.4 / 4.2<br>(62.7 / 4.3) | 96.0 / 9.7<br>(105 / 10.9) | 95.9 / 9.8<br>(105 / 10.9) | 95.7 / 9.7<br>(105 / 10.9) |
| `mathri_asinhf_p16_x8` | [-π/2, π/2] | 77.1 / 2.7<br>(85.7 / 3.2) | 148 / 9.4<br>(161 / 10.7) | 148 / 9.5<br>(161 / 10.6) | 148 / 9.5<br>(161 / 10.7) |
| | All (log-uniform) | 78.9 / 3.2<br>(88.2 / 3.6) | 147 / 9.5<br>(161 / 10.7) | 148 / 9.5<br>(161 / 10.7) | 147 / 9.5<br>(160 / 10.7) |
| `mathri_asinhf_p16_x16` | [-π/2, π/2] | 79.5 / 2.6<br>(90.5 / 3.0) | 178 / 8.8<br>(197 / 10.0) | 178 / 8.8<br>(197 / 9.9) | 178 / 8.8<br>(197 / 10.2) |
| | All (log-uniform) | 82.6 / 2.9<br>(92.7 / 3.2) | 178 / 8.9<br>(197 / 10.2) | 178 / 8.8<br>(196 / 10.0) | 178 / 8.8<br>(197 / 10.2) |
| `mathri_asinhf_in` | [-π/2, π/2] | 54.8 / 10.1<br>(113 / 16.2) | 114 / 17.7<br>(114 / 16.2) | 114 / 17.7<br>(114 / 16.1) | 114 / 17.7<br>(114 / 16.2) |
| | All (log-uniform) | 62.5 / 21.6<br>(82.2 / 21.2) | 84.6 / 22.4<br>(82.2 / 21.3) | 84.3 / 22.3<br>(82.2 / 21.2) | 84.9 / 22.4<br>(82.4 / 21.3) |
| `mathri_asinhf_in_x4` | [-π/2, π/2] | 71.7 / 8.9<br>(126 / 13.2) | 126 / 13.4<br>(126 / 13.2) | 126 / 13.4<br>(126 / 13.2) | 126 / 13.4<br>(126 / 13.2) |
| | All (log-uniform) | 106 / 13.3<br>(126 / 14.0) | 126 / 14.4<br>(126 / 13.9) | 126 / 14.4<br>(126 / 13.9) | 126 / 14.4<br>(126 / 13.9) |
| `mathri_asinhf_in_x8` | [-π/2, π/2] | 110 / 9.3<br>(164 / 12.4) | 158 / 12.6<br>(164 / 12.5) | 159 / 12.6<br>(163 / 12.5) | 158 / 12.5<br>(164 / 12.4) |
| | All (log-uniform) | 157 / 12.7<br>(159 / 13.2) | 157 / 13.2<br>(158 / 13.2) | 157 / 13.3<br>(158 / 13.2) | 157 / 13.2<br>(158 / 13.2) |
| `mathri_asinhf_in_x16` | [-π/2, π/2] | 164 / 9.7<br>(201 / 11.0) | 201 / 11.2<br>(200 / 11.1) | 201 / 11.2<br>(200 / 11.1) | 201 / 11.2<br>(201 / 11.1) |
| | All (log-uniform) | 246 / 13.8<br>(209 / 11.8) | 209 / 11.8<br>(209 / 11.8) | 208 / 11.7<br>(210 / 11.8) | 210 / 11.8<br>(209 / 11.8) |
| Apple `atanhf` | (-1, 1) | 57.2 / 16.1 | 56.9 / 16.0 | 57.0 / 15.9 | 57.0 / 15.9 |
| | All (log-uniform) | 21.2 / 10.1 | 21.1 / 10.1 | 21.2 / 10.1 | 21.1 / 10.1 |
| glibc `atanhf` | (-1, 1) | 125 / 53.6 | 125 / 53.5 | 125 / 53.6 | 125 / 53.6 |
| | All (log-uniform) | 35.6 / 15.8 | 35.6 / 15.8 | 35.6 / 15.8 | 35.6 / 15.8 |
| musl `atanhf` | (-1, 1) | 117 / 34.5 | 117 / 34.6 | 117 / 34.5 | 117 / 34.5 |
| | All (log-uniform) | 39.5 / 16.0 | 39.7 / 16.1 | 39.6 / 16.1 | 39.6 / 16.1 |
| LLVM-libc `atanhf` | (-1, 1) | 58.5 / 12.4 | 58.4 / 12.2 | 58.4 / 12.2 | 58.4 / 12.2 |
| | All (log-uniform) | 29.6 / 10.7 | 29.6 / 10.4 | 29.5 / 10.4 | 29.6 / 10.4 |
| CORE-MATH `atanhf` | (-1, 1) | 47.1 / 10.2 | 47.0 / 10.2 | 47.0 / 10.2 | 46.9 / 10.2 |
| | All (log-uniform) | 12.8 / 7.5 | 12.8 / 7.5 | 12.8 / 7.5 | 12.8 / 7.5 |
| `mathri_atanhf_cr` | (-1, 1) | 50.3 / 6.7<br>(81.3 / 12.6) | 50.4 / 6.7<br>(81.3 / 12.6) | 50.4 / 6.7<br>(81.3 / 12.6) | 50.3 / 6.7<br>(81.3 / 12.6) |
| | All (log-uniform) | 19.7 / 9.3<br>(24.7 / 6.1) | 19.8 / 9.3<br>(24.7 / 6.1) | 19.7 / 9.3<br>(24.7 / 6.1) | 19.7 / 9.3<br>(24.7 / 6.1) |
| `mathri_atanhf_cr_x4` | (-1, 1) | 88.0 / 7.9<br>(94.6 / 9.0) | 89.0 / 7.9<br>(93.7 / 9.1) | 87.9 / 7.8<br>(93.5 / 9.0) | 89.0 / 7.9<br>(93.8 / 9.0) |
| | All (log-uniform) | 53.9 / 5.0<br>(56.0 / 5.4) | 54.0 / 5.0<br>(56.1 / 5.3) | 54.2 / 5.0<br>(56.3 / 5.3) | 54.1 / 5.1<br>(56.2 / 5.4) |
| `mathri_atanhf_cr_x8` | (-1, 1) | 114 / 7.8<br>(121 / 8.4) | 114 / 7.9<br>(121 / 8.4) | 114 / 7.9<br>(120 / 8.4) | 114 / 7.9<br>(120 / 8.4) |
| | All (log-uniform) | 93.2 / 6.6<br>(95.2 / 6.8) | 93.2 / 6.7<br>(96.4 / 6.9) | 93.5 / 6.6<br>(96.5 / 6.9) | 93.2 / 6.6<br>(96.3 / 6.9) |
| `mathri_atanhf_cr_x16` | (-1, 1) | 149 / 8.0<br>(157 / 9.0) | 150 / 7.9<br>(156 / 8.5) | 151 / 7.9<br>(158 / 8.6) | 151 / 7.9<br>(158 / 8.7) |
| | All (log-uniform) | 142 / 7.5<br>(146 / 8.0) | 141 / 7.5<br>(147 / 7.9) | 142 / 7.4<br>(148 / 7.7) | 142 / 7.4<br>(148 / 7.8) |
| `mathri_atanhf_p0` | (-1, 1) | 59.3 / 7.0<br>(66.3 / 8.5) | 71.8 / 7.6<br>(79.2 / 9.2) | 71.9 / 7.6<br>(79.2 / 9.2) | 71.8 / 7.6<br>(79.2 / 9.2) |
| | All (log-uniform) | 12.6 / 6.8<br>(13.6 / 6.0) | 14.1 / 6.1<br>(14.8 / 6.9) | 14.1 / 6.1<br>(14.8 / 7.0) | 14.1 / 6.1<br>(14.8 / 6.9) |
| `mathri_atanhf_p0_x4` | (-1, 1) | 81.2 / 6.8<br>(89.4 / 7.7) | 94.5 / 9.7<br>(102 / 10.6) | 94.6 / 9.7<br>(102 / 10.6) | 94.7 / 9.7<br>(102 / 10.6) |
| | All (log-uniform) | 43.3 / 5.7<br>(45.9 / 5.8) | 48.4 / 6.1<br>(50.3 / 6.5) | 48.4 / 6.1<br>(50.3 / 6.5) | 48.7 / 6.1<br>(51.2 / 6.5) |
| `mathri_atanhf_p0_x8` | (-1, 1) | 106 / 6.7<br>(115 / 7.5) | 125 / 9.0<br>(140 / 10.0) | 125 / 9.0<br>(148 / 17.8) | 125 / 9.0<br>(140 / 10.0) |
| | All (log-uniform) | 85.7 / 6.2<br>(91.6 / 6.5) | 96.1 / 7.5<br>(104 / 8.1) | 96.0 / 7.5<br>(120 / 14.3) | 95.8 / 7.5<br>(103 / 8.0) |
| `mathri_atanhf_p0_x16` | (-1, 1) | 129 / 6.4<br>(143 / 7.1) | 165 / 8.6<br>(178 / 9.2) | 165 / 8.6<br>(176 / 9.3) | 163 / 8.4<br>(178 / 9.3) |
| | All (log-uniform) | 120 / 5.9<br>(131 / 6.5) | 148 / 7.9<br>(158 / 8.2) | 149 / 7.8<br>(158 / 8.4) | 148 / 8.0<br>(160 / 8.5) |
| `mathri_atanhf_p2_x4` | (-1, 1) | 57.2 / 2.8<br>(96.3 / 7.5) | 94.2 / 9.8<br>(102 / 10.6) | 94.2 / 9.7<br>(102 / 10.6) | 94.2 / 9.8<br>(102 / 10.6) |
| | All (log-uniform) | 34.3 / 3.9<br>(54.4 / 6.0) | 47.9 / 6.3<br>(49.9 / 6.8) | 48.1 / 6.3<br>(50.1 / 6.6) | 47.9 / 6.3<br>(50.2 / 6.7) |
| `mathri_atanhf_p2_x8` | (-1, 1) | 80.2 / 3.0<br>(122 / 7.3) | 144 / 9.4<br>(154 / 10.6) | 143 / 9.5<br>(160 / 18.8) | 142 / 9.4<br>(154 / 10.5) |
| | All (log-uniform) | 71.6 / 3.8<br>(105 / 7.2) | 111 / 8.1<br>(118 / 8.9) | 111 / 8.1<br>(126 / 14.9) | 112 / 8.1<br>(118 / 8.8) |
| `mathri_atanhf_p2_x16` | (-1, 1) | 85.5 / 3.0<br>(138 / 6.3) | 180 / 8.7<br>(195 / 9.7) | 180 / 8.8<br>(195 / 9.6) | 180 / 8.8<br>(194 / 9.5) |
| | All (log-uniform) | 82.8 / 3.1<br>(132 / 6.6) | 162 / 8.0<br>(176 / 8.8) | 162 / 8.1<br>(176 / 8.8) | 162 / 8.0<br>(174 / 8.5) |
| `mathri_atanhf_p6_x4` | (-1, 1) | 56.7 / 2.9<br>(76.3 / 3.9) | 94.1 / 9.7<br>(102 / 10.5) | 94.1 / 9.7<br>(102 / 10.6) | 94.2 / 9.7<br>(102 / 10.5) |
| | All (log-uniform) | 42.4 / 4.8<br>(49.1 / 4.9) | 47.8 / 6.4<br>(50.4 / 6.7) | 47.0 / 6.4<br>(50.1 / 6.7) | 48.3 / 6.3<br>(50.1 / 6.7) |
| `mathri_atanhf_p6_x8` | (-1, 1) | 81.3 / 3.3<br>(102 / 4.6) | 141 / 9.5<br>(155 / 10.5) | 141 / 9.5<br>(160 / 18.8) | 141 / 9.5<br>(154 / 10.5) |
| | All (log-uniform) | 80.2 / 4.8<br>(91.7 / 5.2) | 111 / 8.2<br>(118 / 8.9) | 111 / 8.3<br>(126 / 14.8) | 111 / 8.3<br>(118 / 8.9) |
| `mathri_atanhf_p6_x16` | (-1, 1) | 86.6 / 3.2<br>(109 / 4.3) | 180 / 8.9<br>(195 / 10.0) | 180 / 8.8<br>(194 / 10.0) | 180 / 8.9<br>(195 / 9.9) |
| | All (log-uniform) | 88.1 / 3.6<br>(109 / 4.4) | 163 / 8.2<br>(176 / 9.1) | 164 / 8.2<br>(177 / 9.1) | 164 / 8.2<br>(176 / 8.9) |
| `mathri_atanhf_p16` | (-1, 1) | 57.7 / 6.5<br>(64.2 / 6.8) | 71.5 / 9.0<br>(79.2 / 10.0) | 71.5 / 9.0<br>(79.2 / 10.0) | 71.5 / 9.0<br>(79.2 / 10.0) |
| | All (log-uniform) | 10.9 / 7.9<br>(11.2 / 7.9) | 13.6 / 7.7<br>(14.2 / 8.8) | 13.6 / 7.7<br>(14.2 / 8.8) | 13.6 / 7.7<br>(14.2 / 8.8) |
| `mathri_atanhf_p16_x4` | (-1, 1) | 43.8 / 2.1<br>(50.0 / 2.3) | 94.1 / 9.7<br>(102 / 10.6) | 94.1 / 9.7<br>(102 / 10.7) | 94.2 / 9.7<br>(102 / 10.6) |
| | All (log-uniform) | 37.5 / 4.7<br>(39.9 / 5.0) | 47.9 / 6.4<br>(50.1 / 6.8) | 47.9 / 6.4<br>(50.2 / 6.6) | 47.4 / 6.3<br>(50.1 / 6.7) |
| `mathri_atanhf_p16_x8` | (-1, 1) | 69.7 / 2.4<br>(76.4 / 2.6) | 141 / 9.5<br>(155 / 10.6) | 141 / 9.5<br>(160 / 18.8) | 142 / 9.5<br>(154 / 10.6) |
| | All (log-uniform) | 73.8 / 4.4<br>(77.1 / 4.5) | 111 / 8.3<br>(119 / 8.8) | 111 / 8.3<br>(126 / 14.9) | 111 / 8.3<br>(118 / 8.8) |
| `mathri_atanhf_p16_x16` | (-1, 1) | 73.6 / 2.3<br>(79.8 / 2.6) | 180 / 8.9<br>(195 / 9.7) | 180 / 8.9<br>(194 / 9.7) | 180 / 8.9<br>(194 / 9.7) |
| | All (log-uniform) | 77.6 / 3.1<br>(83.4 / 3.2) | 164 / 8.2<br>(176 / 9.1) | 162 / 8.1<br>(177 / 9.1) | 161 / 8.2<br>(178 / 8.9) |
| `mathri_atanhf_in` | (-1, 1) | 67.2 / 10.7<br>(96.0 / 14.0) | 95.7 / 15.2<br>(96.0 / 13.9) | 95.8 / 15.1<br>(96.0 / 13.9) | 95.8 / 15.2<br>(96.0 / 13.9) |
| | All (log-uniform) | 25.3 / 8.4<br>(27.2 / 7.1) | 28.9 / 8.9<br>(27.2 / 7.0) | 28.9 / 8.9<br>(27.3 / 7.0) | 28.9 / 8.9<br>(27.3 / 7.1) |
| `mathri_atanhf_in_x4` | (-1, 1) | 80.3 / 10.3<br>(103 / 10.5) | 103 / 10.7<br>(103 / 10.5) | 103 / 10.7<br>(103 / 10.5) | 103 / 10.7<br>(103 / 10.5) |
| | All (log-uniform) | 74.2 / 8.8<br>(53.9 / 6.3) | 58.6 / 6.8<br>(53.9 / 6.3) | 58.5 / 6.8<br>(54.1 / 6.3) | 59.8 / 6.8<br>(53.8 / 6.3) |
| `mathri_atanhf_in_x8` | (-1, 1) | 110 / 8.6<br>(135 / 9.3) | 133 / 9.6<br>(135 / 9.3) | 133 / 9.5<br>(134 / 9.3) | 133 / 9.5<br>(135 / 9.3) |
| | All (log-uniform) | 91.3 / 7.8<br>(101 / 7.7) | 102 / 8.1<br>(101 / 7.7) | 102 / 8.1<br>(101 / 7.8) | 102 / 8.1<br>(101 / 7.7) |
| `mathri_atanhf_in_x16` | (-1, 1) | 148 / 8.9<br>(170 / 9.1) | 170 / 9.1<br>(170 / 9.0) | 170 / 9.0<br>(170 / 9.0) | 170 / 9.0<br>(170 / 8.9) |
| | All (log-uniform) | 142 / 7.9<br>(161 / 8.6) | 160 / 8.6<br>(161 / 8.6) | 160 / 8.6<br>(160 / 8.6) | 160 / 8.6<br>(161 / 8.5) |
| Apple `acoshf` | [1, 1+π/2] | 43.7 / 6.2 | 44.0 / 6.2 | 44.0 / 6.2 | 44.0 / 6.2 |
| | All (log-uniform) | 40.0 / 7.5 | 39.9 / 7.5 | 39.9 / 7.5 | 40.0 / 7.5 |
| glibc `acoshf` | [1, 1+π/2] | 112 / 42.2 | 111 / 42.1 | 112 / 42.2 | 111 / 42.2 |
| | All (log-uniform) | 59.5 / 16.1 | 59.5 / 16.0 | 59.3 / 16.0 | 59.0 / 16.1 |
| musl `acoshf` | [1, 1+π/2] | 100 / 22.9 | 101 / 22.7 | 101 / 22.7 | 100 / 22.7 |
| | All (log-uniform) | 54.9 / 11.4 | 54.8 / 11.4 | 54.8 / 11.5 | 54.7 / 11.4 |
| LLVM-libc `acoshf` | [1, 1+π/2] | 59.4 / 10.0 | 59.3 / 10.0 | 59.3 / 10.0 | 59.5 / 10.0 |
| | All (log-uniform) | 59.7 / 29.9 | 59.9 / 29.7 | 60.0 / 29.7 | 60.0 / 29.6 |
| CORE-MATH `acoshf` | [1, 1+π/2] | 64.1 / 11.4 | 63.6 / 11.4 | 63.7 / 11.4 | 63.7 / 11.4 |
| | All (log-uniform) | 59.2 / 8.2 | 59.1 / 8.2 | 59.1 / 8.2 | 59.1 / 8.2 |
| `mathri_acoshf_cr` | [1, 1+π/2] | 36.2 / 5.0<br>(83.9 / 11.9) | 36.2 / 5.0<br>(81.7 / 12.1) | 36.2 / 5.0<br>(81.7 / 12.1) | 36.2 / 5.0<br>(81.7 / 12.1) |
| | All (log-uniform) | 77.0 / 10.8<br>(83.9 / 11.9) | 77.3 / 10.8<br>(81.7 / 12.1) | 77.3 / 10.8<br>(81.7 / 12.1) | 77.3 / 10.8<br>(81.7 / 12.1) |
| `mathri_acoshf_cr_x4` | [1, 1+π/2] | 89.3 / 7.9<br>(95.8 / 9.6) | 89.5 / 7.8<br>(96.8 / 9.6) | 89.6 / 7.9<br>(97.2 / 9.6) | 89.9 / 7.9<br>(96.0 / 9.5) |
| | All (log-uniform) | 89.6 / 7.9<br>(97.2 / 9.6) | 90.0 / 7.9<br>(96.4 / 9.5) | 89.8 / 7.8<br>(96.6 / 9.6) | 89.4 / 7.8<br>(96.9 / 9.5) |
| `mathri_acoshf_cr_x8` | [1, 1+π/2] | 117 / 7.8<br>(127 / 8.9) | 117 / 7.8<br>(127 / 8.9) | 117 / 7.8<br>(127 / 8.9) | 117 / 7.8<br>(127 / 8.9) |
| | All (log-uniform) | 117 / 7.8<br>(127 / 8.9) | 117 / 7.8<br>(127 / 8.9) | 117 / 7.8<br>(127 / 8.9) | 117 / 7.8<br>(127 / 8.9) |
| `mathri_acoshf_cr_x16` | [1, 1+π/2] | 152 / 8.1<br>(163 / 8.4) | 152 / 8.0<br>(163 / 8.5) | 152 / 8.0<br>(163 / 8.3) | 152 / 8.0<br>(163 / 8.5) |
| | All (log-uniform) | 152 / 8.1<br>(163 / 8.4) | 152 / 8.0<br>(164 / 8.5) | 152 / 8.0<br>(163 / 8.4) | 152 / 8.0<br>(164 / 8.4) |
| `mathri_acoshf_p0` | [1, 1+π/2] | 61.0 / 6.3<br>(69.7 / 8.2) | 73.4 / 7.3<br>(82.7 / 8.7) | 73.5 / 7.3<br>(82.7 / 8.7) | 73.5 / 7.2<br>(82.7 / 8.8) |
| | All (log-uniform) | 61.0 / 6.3<br>(69.8 / 8.2) | 73.5 / 7.2<br>(82.7 / 8.7) | 73.5 / 7.3<br>(82.7 / 8.7) | 73.4 / 7.3<br>(82.7 / 8.8) |
| `mathri_acoshf_p0_x4` | [1, 1+π/2] | 78.5 / 6.0<br>(88.9 / 7.3) | 92.3 / 8.9<br>(103 / 10.2) | 92.1 / 8.9<br>(103 / 10.2) | 91.8 / 9.0<br>(103 / 10.2) |
| | All (log-uniform) | 78.5 / 6.0<br>(89.0 / 7.3) | 92.4 / 9.0<br>(103 / 10.2) | 92.1 / 8.9<br>(103 / 10.2) | 91.9 / 8.9<br>(103 / 10.2) |
| `mathri_acoshf_p0_x8` | [1, 1+π/2] | 104 / 6.0<br>(117 / 7.1) | 127 / 8.2<br>(134 / 9.3) | 127 / 8.2<br>(134 / 9.3) | 127 / 8.2<br>(133 / 9.3) |
| | All (log-uniform) | 104 / 6.0<br>(116 / 7.2) | 127 / 8.2<br>(134 / 9.3) | 127 / 8.2<br>(133 / 9.2) | 127 / 8.2<br>(134 / 9.2) |
| `mathri_acoshf_p0_x16` | [1, 1+π/2] | 124 / 5.7<br>(140 / 6.6) | 156 / 7.9<br>(175 / 8.8) | 156 / 7.9<br>(174 / 8.7) | 156 / 7.9<br>(174 / 8.8) |
| | All (log-uniform) | 124 / 5.7<br>(140 / 6.5) | 156 / 7.9<br>(174 / 8.8) | 156 / 7.9<br>(174 / 8.7) | 156 / 7.9<br>(174 / 8.8) |
| `mathri_acoshf_p2_x4` | [1, 1+π/2] | 77.3 / 5.0<br>(101 / 7.6) | 92.2 / 9.0<br>(102 / 10.3) | 92.2 / 9.0<br>(102 / 10.3) | 92.2 / 9.0<br>(102 / 10.3) |
| | All (log-uniform) | 77.6 / 5.0<br>(112 / 14.3) | 92.1 / 9.0<br>(102 / 10.2) | 92.1 / 9.0<br>(102 / 10.2) | 92.1 / 9.0<br>(103 / 10.2) |
| `mathri_acoshf_p2_x8` | [1, 1+π/2] | 103 / 5.4<br>(126 / 7.4) | 142 / 8.9<br>(150 / 9.8) | 143 / 8.9<br>(150 / 9.8) | 142 / 8.9<br>(150 / 9.8) |
| | All (log-uniform) | 103 / 5.4<br>(152 / 14.2) | 142 / 8.9<br>(150 / 9.8) | 143 / 8.9<br>(150 / 9.8) | 142 / 8.9<br>(150 / 9.8) |
| `mathri_acoshf_p2_x16` | [1, 1+π/2] | 116 / 5.7<br>(142 / 6.7) | 172 / 8.6<br>(189 / 9.6) | 172 / 8.6<br>(189 / 9.5) | 172 / 8.5<br>(189 / 9.5) |
| | All (log-uniform) | 116 / 5.6<br>(248 / 13.7) | 172 / 8.6<br>(189 / 9.4) | 172 / 8.5<br>(189 / 9.3) | 172 / 8.5<br>(189 / 9.6) |
| `mathri_acoshf_p3_x4` | [1, 1+π/2] | 63.5 / 3.2<br>(—) | 91.7 / 9.0<br>(—) | 91.6 / 9.0<br>(—) | 91.6 / 9.0<br>(—) |
| | All (log-uniform) | 68.2 / 5.3<br>(—) | 91.6 / 9.0<br>(—) | 91.7 / 9.0<br>(—) | 91.6 / 9.0<br>(—) |
| `mathri_acoshf_p3_x8` | [1, 1+π/2] | 85.8 / 3.3<br>(—) | 141 / 8.8<br>(—) | 141 / 8.7<br>(—) | 141 / 8.7<br>(—) |
| | All (log-uniform) | 98.3 / 4.9<br>(—) | 141 / 8.7<br>(—) | 141 / 8.7<br>(—) | 141 / 8.7<br>(—) |
| `mathri_acoshf_p3_x16` | [1, 1+π/2] | 88.8 / 3.2<br>(—) | 172 / 8.3<br>(—) | 171 / 8.3<br>(—) | 171 / 8.3<br>(—) |
| | All (log-uniform) | 96.6 / 3.7<br>(—) | 171 / 8.3<br>(—) | 172 / 8.3<br>(—) | 172 / 8.3<br>(—) |
| `mathri_acoshf_p6_x4` | [1, 1+π/2] | 60.6 / 3.2<br>(83.5 / 4.5) | 92.1 / 9.0<br>(102 / 10.3) | 92.2 / 9.0<br>(102 / 10.3) | 92.1 / 9.0<br>(102 / 10.3) |
| | All (log-uniform) | 60.8 / 3.2<br>(83.5 / 4.5) | 92.1 / 9.0<br>(102 / 10.3) | 92.1 / 9.0<br>(102 / 10.2) | 92.1 / 9.0<br>(102 / 10.2) |
| `mathri_acoshf_p6_x8` | [1, 1+π/2] | 85.9 / 3.5<br>(109 / 5.1) | 142 / 8.9<br>(150 / 9.9) | 142 / 8.9<br>(150 / 9.9) | 142 / 8.8<br>(150 / 9.8) |
| | All (log-uniform) | 85.9 / 3.5<br>(109 / 5.1) | 142 / 8.8<br>(150 / 9.8) | 142 / 8.8<br>(150 / 9.8) | 142 / 8.8<br>(150 / 9.9) |
| `mathri_acoshf_p6_x16` | [1, 1+π/2] | 93.2 / 3.6<br>(118 / 5.2) | 172 / 8.3<br>(190 / 9.5) | 171 / 8.3<br>(190 / 9.4) | 172 / 8.3<br>(190 / 9.4) |
| | All (log-uniform) | 93.1 / 3.6<br>(118 / 5.2) | 172 / 8.3<br>(190 / 9.4) | 172 / 8.3<br>(190 / 9.4) | 171 / 8.4<br>(190 / 9.4) |
| `mathri_acoshf_p16_x4` | [1, 1+π/2] | 48.1 / 2.3<br>(57.6 / 2.8) | 92.2 / 9.0<br>(102 / 10.3) | 92.2 / 9.0<br>(102 / 10.2) | 92.2 / 9.0<br>(102 / 10.3) |
| | All (log-uniform) | 48.1 / 2.3<br>(57.8 / 2.8) | 92.1 / 9.0<br>(102 / 10.3) | 92.1 / 9.0<br>(102 / 10.2) | 92.2 / 9.0<br>(102 / 10.2) |
| `mathri_acoshf_p16_x8` | [1, 1+π/2] | 73.2 / 2.6<br>(82.6 / 3.2) | 142 / 8.9<br>(150 / 9.9) | 142 / 8.9<br>(151 / 10.0) | 142 / 8.9<br>(152 / 9.9) |
| | All (log-uniform) | 73.2 / 2.6<br>(82.6 / 3.1) | 142 / 8.8<br>(150 / 9.8) | 142 / 8.9<br>(151 / 9.8) | 142 / 8.9<br>(150 / 9.8) |
| `mathri_acoshf_p16_x16` | [1, 1+π/2] | 76.6 / 2.4<br>(87.5 / 3.0) | 171 / 8.3<br>(189 / 9.5) | 171 / 8.3<br>(189 / 9.6) | 171 / 8.4<br>(189 / 9.3) |
| | All (log-uniform) | 76.4 / 2.4<br>(87.6 / 3.0) | 172 / 8.3<br>(189 / 9.4) | 171 / 8.3<br>(189 / 9.5) | 171 / 8.3<br>(189 / 9.4) |
| `mathri_acoshf_in` | [1, 1+π/2] | 51.1 / 8.5<br>(102 / 14.8) | 102 / 16.5<br>(102 / 14.7) | 102 / 16.5<br>(102 / 14.7) | 102 / 16.5<br>(102 / 14.7) |
| | All (log-uniform) | 73.3 / 10.2<br>(102 / 14.7) | 102 / 16.5<br>(102 / 14.7) | 102 / 16.4<br>(102 / 14.7) | 102 / 16.5<br>(102 / 14.7) |
| `mathri_acoshf_in_x4` | [1, 1+π/2] | 61.6 / 6.3<br>(106 / 11.0) | 105 / 11.1<br>(105 / 10.9) | 106 / 11.2<br>(105 / 10.9) | 105 / 11.1<br>(105 / 10.9) |
| | All (log-uniform) | 88.6 / 9.0<br>(106 / 11.0) | 106 / 11.1<br>(105 / 10.9) | 105 / 11.2<br>(105 / 10.9) | 105 / 11.1<br>(105 / 10.9) |
| `mathri_acoshf_in_x8` | [1, 1+π/2] | 89.0 / 6.4<br>(138 / 10.1) | 136 / 10.3<br>(136 / 10.1) | 136 / 10.3<br>(135 / 10.1) | 136 / 10.2<br>(136 / 10.1) |
| | All (log-uniform) | 122 / 8.7<br>(138 / 10.0) | 136 / 10.2<br>(136 / 10.1) | 136 / 10.2<br>(137 / 10.1) | 136 / 10.2<br>(136 / 10.1) |
| `mathri_acoshf_in_x16` | [1, 1+π/2] | 116 / 6.3<br>(172 / 9.3) | 177 / 9.6<br>(173 / 9.3) | 176 / 9.5<br>(172 / 9.3) | 177 / 9.5<br>(172 / 9.3) |
| | All (log-uniform) | 163 / 9.0<br>(172 / 9.3) | 177 / 9.5<br>(172 / 9.3) | 176 / 9.5<br>(173 / 9.3) | 177 / 9.5<br>(172 / 9.3) |

## Programs

The three functions share one kernel, `L(u) ≈ log(1 + u)` in binary64 for an argument `u ≥ 0`, and round once to binary32 (`Mathri/Asinh/F32/Fn.lean`). The kernel is the FMA-free binary64 `log2_p0` ([log2.md](log2.md#without-fma), `l64nKer`, with the data `Mathri.Log2.F64.Data.W`) on `vh = RN(1 + u)`, with a correction for the part of `1 + u` that `vh` loses:

    vh = 1 + u,  vl = u - (vh - 1),  q = vl/vh       vh + vl = 1 + u for u ≤ 2^52
    (h, l) = log2 vh
    L(u) = h·LN2 + (l·LN2 + q)                       LN2 = RN(log 2) = 0x3fe62e42fefa39ef

`vh` is at least 1, so the scaling of subnormals in `log2`'s shell (`l64Pre`) does nothing. For `u ≤ 2^52`, `vh - 1` and `vl` are exact, `q = RN(D)` with `D = (1 + u - vh)/vh`, `|D| ≤ 2^-53·(1 + 2^-50)`, and `log(1 + u) = log vh + log(1 + D)` (`lpA` in `Mathri/Asinh/F32/Kernel.lean`); above, `log(1 + u) > 36`, and `q` and `log(1 + u) - log vh` together are within `3·2^-53` (`lpB`). The rounding errors of the four operations around the kernel add to those of `log2` (`lp_real` in `Err.lean`): `L(u)` is within `8·2^-53` of `log(1 + u)` relatively, for `2^-200 ≤ u ≤ 2^130` (`lpF_spec`), and `L(0) = 0` exactly (`lpF_zero`).

With `a = |x|` (`x` itself for `acoshf`), in binary64:

| | argument | the function |
|---|---|---|
| `asinhf` | `u = a + a²/(1 + √(1 + a²))` | `log(1 + u)` |
| `acoshf` | `t = x - 1`,  `u = t + √(t·(t + 2))` | `log(1 + u)` |
| `atanhf` | `u = 2a/(1 - a)` | `log(1 + u)·0.5` |

`a·a` rounds, `1 + a·a` rounds, and the square root is the IEEE operation, the MathriIR node `sqrt64`, printed as an SSE2 or AArch64 instruction so that the C depends neither on libm nor on `errno`. `x - 1` is exact up to `x = 2` (Sterbenz), `a + a` always, `1 - a` from `a = 1/2` up, and the halving of `atanhf` is exact. Each rounding is relative within `v = 2^-53 + 2^-500`, since every operand is above `2^-500`, and the relative errors add through the chains (`rn_step`, `sqrt_step`, `mul_step`, `div_step` in `Red.lean`): `u` is within `3.54·v`, `4.04·v` and `2.02·v` of its exact value, which puts `log(1 + u)` within 4, 6 and `3·2^-53` of the function (`asinhArg_spec`, `acoshArg_spec`, `atanhArg_spec`; `log_step` turns a relative error `δ` of `u` into `δ·(1 + 2δ)` of `log(1 + u)`). Together with `L`, every kernel is within `16·2^-53` of its function (`asinhKer_ok`, `acoshKer_ok`, `atanhKer_ok` in `Core.lean`, in the form `KerOK` the shells of `Spec.lean` take). That is far below half an ulp, so the `_p0` programs are faithful with no axiom (`asinhfG_faithful`, `acoshfG_faithful` and `atanhfG_faithful` in [`Mathri/Asinh/F32/Spec.lean`](../Mathri/Asinh/F32/Spec.lean); the programs are `Mathri.Asinh.F32.Inst`).

The other inputs are fixed, on the words:

| | domain | other inputs |
|---|---|---|
| `asinhf` | every finite `x`, odd | `±∞` give `±∞`; `±0` give `±0`; NaN gives NaN |
| `acoshf` | finite `x ≥ 1` (words `0x3f800000 … 0x7f7fffff`) | `acoshf(1) = +0` (`lpF_zero`); `+∞` gives `+∞`; every input below 1, `-∞` and NaN give a NaN |
| `atanhf` | `|x| < 1`, odd | `±1` give `±∞`; every input outside `[-1, 1]`, `±∞` included, and NaN give a NaN; `±0` give `±0` |

`acoshf` tests `ux - 0x3f800000` against `0x40000000` and `0x40000001`, which separates the finite `x ≥ 1` and `+∞` from the rest with one subtraction.

These programs use no FMA (the `log2` kernel is its FMA-free one). `mathri_<f>_cr` now runs the [CellPoly](#cellpoly) program instead: the FMA-free kernels of `Mathri.Asinh.F32.CR.CellPoly.Inst` without FMA, those of `CellPoly.FmaInst` with FMA ([With FMA](#with-fma)); both round correctly, so the results are the same on every target. `mathri_<f>_in` runs the FMA-free `CellPoly.Inst` kernels in both builds. `mathri_<f>_p0` (`Mathri/Asinh/F32/P0/Fast*.lean`, data from [`tools/synth_asinhf_p0.py`](../tools/synth_asinhf_p0.py)) replaces the double-double `log2` kernel with a 64-entry single-double `log(1 + u)` kernel in binary64 (with an Estrin polynomial of degree 4 for `log(1 + r) - r`, proved faithful in every IEEE rounding mode without a mode guard, with and without FMA); tiny inputs (`|x| < 2^-12` for `asinhf` and `atanhf`, `x = 1` for `acoshf`) return `x` or `+0` directly. The exhaustive test `tests/exhaustive_sinf.c` checks the `_p0` programs on all 2<sup>32</sup> words in every rounding mode against MPFR (through the reference table of the function, `tests/reftab.h`), with the special inputs above.

### The half-angle kernel

`mathri_asinhf_p3`, `mathri_acoshf_p3` (within 2<sup>3</sup> ulp) and `mathri_atanhf_p2` (within 2<sup>2</sup>), with FMA, are the binary32 forms of the binary64 [half-angle kernel](asinh.md#the-half-angle-kernel-p2-p3-and-p26): `F = k·(λ/2·log 2) + λ·artanh s`, with no table and one division, all in binary32 (`Mathri/Asinh/F32/HalfFn.lean`). `Q` has degree 3 (2<sup>-28.4</sup>, `hq4_ok`). Their ranges:

* `atanhf_p2`: `2^-12 ≤ |x| < 1`, and `x` below, in line. On the last two numbers below 1 `1 + 2^k` is not a binary32, but `(1 + |x|)/(1 - |x|)` is `2^k` to 2<sup>-24</sup>: the numerator of `s` is put to `0` there (`atHalfT_spec` in `HalfAtanhLast.lean`).
* `acoshf_p3`: all of `1 < x < ∞`. From 2<sup>12</sup> on the kernel gets `x/8` with `k + 4` for `k`, since `arcosh x` is within 2<sup>-24</sup> of `log 2x` (`acHalfV_spec` in `HalfLarge.lean`), so that a vector of small and large arguments runs it once.
* `asinhf_p3`: `2^-12 ≤ |x| < 2^60`; elsewhere the program of `asinhf_p0`, in line.

In the lanes of tiny inputs next to others, the kernel runs on `2^-12`, the maximum of two words. On the special values `mathri_<f>_p0` runs, cold for the first two, and it runs outside round-to-nearest (`…_any`). The proofs share the real analysis with binary64 ([`Mathri/Asinh/HalfReal.lean`](../Mathri/Asinh/HalfReal.lean)); the theorems are `asHalfFn_spec`, `acHalfFn_spec` and `atHalfFn_spec` in `Mathri/Asinh/F32/HalfSpec.lean`, with no axiom.

Over all binary32 inputs the largest errors are 3.88, 3.15 and 1.27 ulp for `asinhf_p3`, `acoshf_p3` and `atanhf_p2` (scalar, against the binary64 libm).

On the cloud machine of [log.md](log.md#the-fast-path-of-cr) (Intel Xeon, 2.1 GHz, AVX-512, clang 18), TSC cycles, latency / throughput per element, the inputs of the timings above, with the programs they replaced in the ladders:

| | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| `mathri_asinhf_p3` | 46.4 / 10.2 | 46.5 / 2.7 | 46.8 / 1.3 | 64.8 / 1.1 |
| `p6` | 53.6 / 11.9 | 49.4 / 2.9 | 48.9 / 1.4 | 61.4 / 1.1 |
| `mathri_acoshf_p3` | 44.9 / 9.7 | 46.5 / 2.7 | 46.5 / 1.4 | 63.1 / 1.2 |
| `p2` | 45.8 / 12.4 | 52.2 / 4.5 | 54.2 / 2.4 | 75.7 / 2.2 |
| `p6` | 53.9 / 10.9 | 47.4 / 2.9 | 46.8 / 1.4 | 59.0 / 1.2 |
| `mathri_atanhf_p2` | 38.8 / 7.9 | 39.0 / 2.4 | 39.7 / 1.2 | 53.1 / 0.9 |
| `p2` before | 42.2 / 10.9 | 53.7 / 4.2 | 56.4 / 2.3 | 77.0 / 1.9 |
| `p6` | 40.9 / 11.3 | 46.2 / 2.5 | 45.9 / 1.3 | 54.9 / 1.0 |

On inputs uniform in the exponent over the whole domain the arms in line replace calls made lane by lane: `mathri_atanhf_p2_x16` takes 1.0 cycle an element where it took 19.5.

`p6` of `asinhf` and `atanhf` and `asinhf_p2` are work versions with FMA since. The SPMD versions of `mathri_acoshf_p6` keep its program, which over the whole range is a little faster than `p3`, and those of `mathri_acoshf_p2` theirs, which has less latency than `p0`. In scalar code `mathri_asinhf_cr` and `mathri_acoshf_cr` are faster than `p3`, and the public names run them (on the M4, `asinhf_p0`). The scalar names from `atanhf_p2` to `p15` run `p2` on x86 and `mathri_atanhf_cr` elsewhere.

### Within 4 ulp, on `logf`'s kernel

`mathri_asinhf_p2`, a work version, `mathri_acoshf_p2` and the FMA-free `mathri_atanhf_p2` compute in binary32 arithmetic with FMA (`Mathri/Asinh/F32/P2/Fn.lean`). Their kernel is `mathri_logf_p1`'s ([logf.md](logf.md), [log2f.md](log2f.md#within-2-ulp)), with its reduction, tables and coefficients (`PE` in `Mathri/Log2/F32/P1/Data.lean`), applied to `(vh + vl)·2^adj`, a sum of two binary32 values:

    ix = bits(vh),  kk = (ix + 2^30 - OFF) >> 23,  j = ((ix + 2^30 - OFF) >> 16) mod 128
    z  = value of (ix - kk·2^23 + 2^30)                  vh = 2^(kk-128)·z
    w  = fma(z, R[j], -1),  kf = kk + adj - 128
    s  = fma(kf, CH, Lh[j]),  lo = fma(kf, CL, Ll[j])
    c  = (vl·2^(128-kk))·R[j],  lo2 = fma(-w, c, lo + c)  ≈ lo + log(1 + vl/vh)
    log((vh + vl)·2^adj) ≈ s + fma(w, C0, fma(w·w, q, lo2)),  q = fma(w, fma(w, C3, C2), C1)

`2^(128-kk)` is the word `(255 - kk)·2^23`, so `vl·2^(128-kk)` is exact. For `1 ≤ vh < 2^126`, `|vl| ≤ 2^-23·vh`, `adj ≤ 3` and `X = (vh + vl)·2^adj ≥ 1 + 2^-13`, the result is within `2·2^-24·log X` (`a2Ker_spec` in `Kernel.lean`; the real analysis in `KerReal.lean` and `KerGen.lean`).

With `a = |x|`:

| | input | `vh`, `vl`, `adj` | error of the argument |
|---|---|---|---|
| `asinhf` | `2^-12 ≤ a < 2^12` | `u = fma(a, a/(1 + √fma(a, a, 1)), a)`, `vh = 1 + u`, `vl = u - (vh - 1)`, 0 | `1.9·2^-24` (`ArgAsinh.lean`) |
| | `2^12 ≤ a` finite | `a/4`, 0, 3: `log 2a` | `2^-29` |
| `acoshf` | `1 + 2^-23 ≤ x < 2^12` | `s = √fma(x, x, -1)`, `vh = x + s`, `vl = s - (vh - x)` (Fast2Sum), 0 | `1.7·2^-24` (`ArgAcosh.lean`) |
| | `2^12 ≤ x` finite | `x/4`, 0, 3: `log 2x` | `2^-27` |
| `atanhf`, without FMA | `2^-12 ≤ a ≤ 1 - 2^-22` | `u = (a + a)/(1 - a)`, `vh = 1 + u`, `vl = u - (vh - 1)`, 0; the kernel halved | |

The errors are relative to the function, in `2^-24·|f(x)|`; a relative error `δ` of `u` costs `δ·(1 + 2δ)·u/(1 + u)` relatively in `log(1 + u)` (`log_step32` in `Ops.lean`), and `u/(1 + u) ≤ log(1 + u)·(2 + u)/(2 + 2u)` keeps it within the function's own size. With the kernel's `2·2^-24` and the last rounding the total is within `4·2^-24·|f(x)|`, at most 4 ulp (`a2_combine`, `a2_ulp` in `Arg.lean`). The sign of `x` goes back on the word (`Mathri.F32.sgnOr`). The small and large arms of `asinhf` and `acoshf` both run, the small one on 0 or 1 in place of a large input so that it raises no flag, and a select picks one. Every other input (`|x| < 2^-12`, the ends `±1` of `atanhf`, `x = 1` of `acoshf`, infinities, NaNs and the outside of each domain) runs `mathri_<f>_p0`, whose values and special cases are the ones above. The theorems are `a2AsinhFn_spec` and `a2AcoshFn_spec` in `Spec.lean`, and the programs `Mathri.Asinh.F32.P2.Inst`.

Over all 2<sup>32</sup> words the largest errors are 1.53 and 1.61 ulp for `asinhf` and `acoshf` (against the binary64 libm). These programs need FMA, and outside round-to-nearest they return `mathri_<f>_p0` instead, with no mode switch (`Mathri.Asinh.F32.P2.Inst.{asinhf,acoshf,atanhf}_p2_any`, through `Mathri.Registry.altModes32`). Without FMA they have FMA-free variants of their own ([below](#without-fma)).

### Within 2<sup>6</sup> and 2<sup>16</sup> ulp

`mathri_<f>_p6` and `mathri_<f>_p16` (`Mathri/Asinh/F32/Pn/Fn.lean`) drop the table and the two-word argument: everything is binary32 arithmetic with FMA, and the kernel is `logf_pN`'s table-free one ([log2f.md](log2f.md#within-26-and-216-ulp)) on a single binary32 `v ≥ 1/2`, with an exponent adjustment `n ∈ {0, 1}` for `log(2a)`:

    ix = bits(v),  kk = (ix + 2^30 - OFF) >> 23
    z  = value of (ix - kk·2^23 + 2^30),  f = z - 1             v = 2^(kk-128)·z, f exact
    kf = value of (kk + 0x4b000000 + n) - (2^23 + 128)          = kk + n - 128, exact
    ker(v, n) = fma(f, P(f), kf·C)  ≈ log(v·2^n)                 C = RN(log 2)

`kf` is read off the word `kk + 0x4b000000 + n`, the binary32 `2^23 + kk + n`, which saves the integer-to-float conversion that the SPMD versions pay per lane. For finite `v ≥ 2^-126` the kernel is within `κ = 1.07(φ + 2^-21) + 2^-20` of `log(v·2^n)`, relatively (`ahKer_spec` in `Ker.lean`, the proof of `lp32Fast_spec` with the new `kf`), where `φ` is the fit of `P` (`LP32Inst`). With `a = |x|`:

| | small arm | log arm | `log(2a)` arm |
|---|---|---|---|
| `asinhf` | `a < T`: `a + a³·Qs(a²)` | `a < 2^12`: `ker(a + √fma(a, a, 1), 0)` | `ker(a, 1)` |
| `acoshf` | `x < 1 + T`: `√(2t)·(1 + t·R(t))`, `t = x - 1` exact | `x < 2^12`: `ker(x + √fma(x, x, -1), 0)` | `ker(x, 1)` |
| `atanhf` | `a < T`: `a + a³·Qt(a²)` | `ker((1 + a)/(1 - a), 0)·1/2` | |

The odd arms are `fma(a·t, Q(t), a)` with `t = RN(a²)`, and the `acoshf` arm `fma(s·t, R(t), s)` with `s = RN(√RN(t + t))`, so that the error stays relative near 0 and near `x = 1` (where `acosh` has a square-root singularity). Every arm runs, the ones an input does not take on `0` or `1` so that they raise no flag, and selects pick the result (no branch in the C). The fast paths take `2^-12 ≤ |x| < ∞`, `1 < x < ∞` and `2^-12 ≤ |x| < 1`; every other input runs `mathri_<f>_p0`.

- `p6`: `P` of degree 6 (the polynomial of `logf_p6`, checked against a tighter `φ = 1/713449`), `T = 1/4`, `Qs` and `Qt` of degree 1 and `R` of degree 2.
- `p16`: `P` of degree 2, `T = 2^-6`, and no polynomial in the small arms: `a` for `asinhf` and `atanhf`, `√(2t)` for `acoshf`.

The coefficients are minimax fits for the relative error, rounded to binary32 ([`tools/synth_asinhf_pn32.py`](../tools/synth_asinhf_pn32.py), `Mathri/Asinh/F32/P6/Data.lean`, `P16/Data.lean`). The fits of the small arms are checked against series with exact rational coefficients, so that no function is evaluated near 0 by `interval`, which loses the relative error there to cancellation (`FitReal.lean`): `asinh` through `sinh` (`|p - arsinh a| ≤ |sinh p - a|`, since `sinh x - x` grows), with `sinh` to degree 9; `acosh` through `arcosh(1 + 2b²) = 2·arsinh b`; `atanh` through the series of `log(1 ± a)` to degree 16 (`Real.abs_log_sub_add_sum_range_le`). `ring` checks the identities between the polynomials and the series, `interval` the bounds of their differences.

The log arms are within `κ·(1 + c/m) + c/m` of the function, relatively (`LogArm.lean`), with `c` the error of the argument in `log`: `2.7·2^-24` for `asinhf` and `acoshf`, whose argument `RN(a + RN(√RN(a² ± 1)))` is within `2.62·(2^-24 + 2^-50)` of its value, and `3.1·2^-24` for `atanhf` (`Arg.lean`); `m` is a lower bound of the function on the arm (`log w ≥ (w - 1)/w`). The small arms are within `(e₁ + e₂)/(1 - d - e₂)` (`Small.lean`, `small_comb`): `e₁ = 8·2^-24` for the rounding of the odd arm, `e₂` the fit and `d = 3/16` the distance of the polynomial to `a`; for `acoshf`, `(e₁ + e₂)/0.9` with `e₁ = 16·2^-24` (`p16`: `2·2^-24`) and `arcosh(1 + t) ≥ 0.9·√(2t)` for `t ≤ 1/4`. The obligations in `Pn/Spec.lean` take any data and the bounds of the tier, which `Inst.lean` checks with `norm_num`, with no axiom (`Mathri.Asinh.F32.P6.Inst`, `P16.Inst`).

Over all 2<sup>32</sup> words (`tests/exhaustive_sinf.c`, the scalar and the x16 versions) the largest errors are 25.0, 7.5 and 24.0 ulp (`p6`) and 36336, 36331.5 and 36335 ulp (`p16`) for `asinhf`, `acoshf` and `atanhf`. Those of `p16` all come from the fit of `P` in the log arms; those of `p6` from the log arm of `asinhf` just above `1/4`, where the argument counts most, and from the fit of `Qt` for `atanhf`. Like `p2` they need FMA, return `mathri_<f>_p0` outside round-to-nearest (`…_p6_any`, `…_p16_any`), and have FMA-free variants ([below](#without-fma)). In throughput `p6` is 1.6–1.9 times as fast as `p2` in the SPMD versions and up to 25% faster in scalar, with about `p2`'s scalar latency; `p16` is a further 25–35% faster in the SPMD versions and 7–17% in scalar latency. Kernels of degree 3 to 5 gained about 10% or less each over `p6` and were not kept.

### Without FMA

Each of `p2`, `p6` and `p16` has an FMA-free variant under the same name, chosen by `-DMATHRI_NO_FMA`; before, those names ran `mathri_<f>_p0`'s FMA-free variant. Outside round-to-nearest they run that variant, as with FMA (`…_p2NoFma_any`, `…_p6NoFma_any`, `…_p16NoFma_any`).

`p2` (`Mathri/Asinh/F32/P2/NoFma/`) does not follow the FMA program, whose two-word argument and kernel lean on FMA at every step. It keeps the binary64 arguments of `p0` (the table [above](#programs)) and takes the logarithm from the FMA-free binary64 kernel of `logf_p0` (`Mathri.Log2.l2nKerF`, the data of `Mathri.Log2.F32.Inst`), which wants a binary32 argument:

    s = RN32(1 + u),  d = ((1 - s) + u)/s       in binary64
    L(u) = K(s)·LN2 + d                         K(s) ≈ log2 s, LN2 = RN(log 2)

`|s - (1 + u)| ≤ (2^-24 + 2^-48)·(1 + u)`, so `D = (1 + u - s)/s` is at most `2^-23` and `log(1 + u) = log s + log(1 + D)` with `|log(1 + D) - D| ≤ 2D²`. `d` is within `2^-51` of `D`, the kernel within `0.6·2^-26` of `log2 s` (`l2nKer_spec`), and `L(u)` within `2^-26·log(1 + u)` of `log(1 + u)` for `log(1 + u) ≥ 2^-13` (`a2nL_spec` in `Ker.lean`). With the argument's `6·2^-53` and the last rounding the result is within `4·2^-24` of the function, `2^2` ulp (`Spec.lean`). The fast paths take `2^-12 ≤ |x| < 2^30`, `1 < x < 2^30` and `2^-12 ≤ |x| < 1`; every other input runs `p0`'s FMA-free variant. A binary32 port of the FMA program (the kernel of `logf_p1` without FMA, `w = (z - c)·R`, and `fma(-w, c, lo + c)` as a product and a sum) measured within 2 ulp and as fast in throughput, but its proof would redo `p2`'s error analysis with less room, while the binary64 program, within 0.57 ulp in a prototype, needs only coarse bounds.

`p6` and `p16` (`Mathri/Asinh/F32/Pn/NoFma/`) are the programs above with each FMA a product and a sum:

    ker(v, n) = RN(RN(f·P(f)) + kc)                    P by Horner, RN(RN(f·p) + c) per step
    odd arms  = RN(RN(RN(a·t)·Q(t)) + a),  acoshf: RN(RN(RN(s·t)·R(t)) + s)
    asinhf    = ker(a + √(RN(a·a) + 1), 0)
    acoshf    = ker(x + √((x - 1)·(x + 1)), 0)          x - 1 and x + 1 exact up to 2^24

The kernel is `logf_pN`'s FMA-free one ([log2f.md](log2f.md#without-fma)), within `κN = 1.07(φ + 2^-21) + 3·2^-21` (`ahKerN_spec` in `Ker.lean`, from `lpn32Horn_spec`). `acoshf`'s argument avoids the cancellation of `RN(x·x) - 1` near 1: its error in `log` is `3.6·2^-24`, `asinhf`'s `3.1·2^-24` (`asn_arg`, `acn_arg` in `Arg.lean`); the odd arms stay within `8·2^-24·a` and `16·2^-24·√(2t)` (`Small.lean`). `p16` keeps its data (`P16.Data`). For `p6` the extra `2^-21` leaves no room for the degree-6 kernel in the log arm of `asinhf` just above `1/4`, so it has a kernel of degree 7 (`Mathri/Asinh/F32/P6/NoFma/Data.lean`, fit `2^-22.3`, from `synth_asinhf_pn32.py nofma`) with `p6`'s small arms. `Pn/NoFma/Spec.lean` and the instances `P6/NoFma.lean`, `P16/NoFma.lean` follow `Pn/Spec.lean`.

`tests/exhaustive_sinf.c` without FMA (the scalar and the x16 versions, all 2<sup>32</sup> words, against MPFR) gives at most 1, 1 and 1 ulp (`p2`), 11, 3 and 24 ulp (`p6`) and 36336, 36331.5 and 36335 ulp (`p16`) for `asinhf`, `acoshf` and `atanhf`.

On Zen 5 (ns per call, throughput / latency, the minimum of two alternating runs of two builds with the objects linked in opposite orders; the ranges of the timings above; `atanhf` without latency, as the bench's chain leaves its domain). "Before" is what the names ran without FMA, `mathri_<f>_p0`'s FMA-free variant; "with FMA" the program with FMA in a build with FMA. The machine was loaded by other builds: some cells' runs differ by up to 30%.

| Function | without FMA | before (`p0`) | with FMA | libm |
|---|---|---|---|---|
| `mathri_asinhf_p2` | 5.5 / 24.2 | 10.4 / 26.1 | 4.1 / 19.3 | 35.3 / 53.3 |
| `mathri_asinhf_p2_x16` | 1.89 / 37.5 | 2.04 / 45.5 | 1.57 / 31.7 | |
| `mathri_asinhf_p6` | 4.1 / 19.3 | 10.4 / 26.1 | 3.0 / 15.8 | |
| `mathri_asinhf_p6_x16` | 0.44 / 24.2 | 2.04 / 45.5 | 0.41 / 20.8 | |
| `mathri_asinhf_p16` | 2.2 / 14.7 | 10.4 / 26.1 | 2.2 / 13.1 | |
| `mathri_asinhf_p16_x16` | 0.34 / 18.3 | 2.04 / 45.5 | 0.34 / 17.3 | |
| `mathri_acoshf_p2` | 4.3 / 18.6 | 8.9 / 22.0 | 2.9 / 13.2 | 20.7 / 40.0 |
| `mathri_acoshf_p2_x16` | 1.77 / 35.2 | 1.92 / 42.1 | 1.29 / 26.5 | |
| `mathri_acoshf_p6` | 3.7 / 16.6 | 8.9 / 22.0 | 2.6 / 13.2 | |
| `mathri_acoshf_p6_x16` | 0.44 / 23.9 | 1.92 / 42.1 | 0.39 / 20.2 | |
| `mathri_acoshf_p16` | 1.7 / 11.7 | 8.9 / 22.0 | 1.5 / 10.2 | |
| `mathri_acoshf_p16_x16` | 0.33 / 18.2 | 1.92 / 42.1 | 0.34 / 17.0 | |
| `mathri_atanhf_p2` | 4.1 | 8.1 | 3.1 | 19.6 |
| `mathri_atanhf_p2_x16` | 1.65 | 1.74 | 1.12 | |
| `mathri_atanhf_p6` | 4.0 | 8.1 | 3.1 | |
| `mathri_atanhf_p6_x16` | 0.44 | 1.74 | 0.38 | |
| `mathri_atanhf_p16` | 2.0 | 8.1 | 1.8 | |
| `mathri_atanhf_p16_x16` | 0.33 | 1.74 | 0.32 | |

`p2` without FMA halves the scalar time of `p0`'s FMA-free variant, but its SPMD versions gain only 5–8%: they spend their time in the binary64 kernel, which `p0` runs as well. `p6` without FMA is as fast as `p2` in scalar throughput and four times as fast in the x16 versions.

## Correct rounding

The previous `mathri_<f>_cr` (`Mathri.Asinh.F32.Inst`, replaced by the [CellPoly](#cellpoly) program) is the same program with the hard cases of its TMD axiom as exceptions, keyed on the word of `|x|` for `asinhf` and `atanhf` and on the word of `x` for `acoshf`. The axioms `Mathri.TMD.asinhf_tmd`, `acoshf_tmd` and `atanhf_tmd` in [`Mathri/Asinh/F32/CR/TMD.lean`](../Mathri/Asinh/F32/CR/TMD.lean) take the margin `16·2^-53·|F|` around every input of the domain: the kernel bound, the same for the three. The domain is the words `0 … 0x7f7fffff` for `asinhf` (the finite `x ≥ +0`), `0x3f800000 … 0x7f7fffff` for `acoshf` and `0 … 0x3f7fffff` for `atanhf` (`+0 ≤ x < 1`). [`tools/tmd_asinhf.c`](../tools/tmd_asinhf.c) decided them with MPFR, with `F` enclosed at 128 bits by directed roundings and an input listed exactly when `RN(lo - b)` and `RN(hi + b)` differ, and found 55, 50 and 5 hard cases. The exceptions return the listed words; `HardOK` checks only that the words are finite binary32 values (`asinhf_hard`, `acoshf_hard`, `atanhf_hard`), and the axiom gives their values. The three promises are `asinhfG_cr`, `acoshfG_cr` and `atanhfG_cr` in `Spec.lean`, under `HypTMD`.

The exhaustive test `tests/exhaustive_sinf_cr.c` checks each function against MPFR on all 2<sup>32</sup> words, bit for bit (`tools/check_c.py`, with `ONLY` to select the function).

The axioms of `asinhf` and `acoshf` are also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.asinhf_tmd_proved` and `acoshf_tmd_proved` in [`Mathri/Asinh/F32/CR/TMDProof.lean`](../Mathri/Asinh/F32/CR/TMDProof.lean) have the axioms' statements and rest on Lean's standard axioms alone, and `MathriTMD.asinhf_cr` and `acoshf_cr` restate the two programs with them. The proof works from the output side, as for `logf`. If `F(x) ± b` round apart, a midpoint `μ = (2^24 + 2J + 1)·2^(e-24)` of the output's binade lies within `b` of `F(x)`, and then `x` lies within `K·2^-60·G(μ)` of `G(μ)`, `G = sinh` or `cosh`. The values `G(μ)` of each output binade are a sum or difference of two geometric sequences, as in `sinhf`. [`tools/gen_asinhf_cert.py`](../tools/gen_asinhf_cert.py) writes one region per function and binade (`Mathri.Asinh.F32.CR.Cert`), and the kernel checks that no binary32 number lies within the margin of a lane (`Mathri.LaneGeo.checkH` against grid points). A flagged lane has exactly one binary32 number near it (`Mathri.LaneGeo.nearH`). That input is a listed hard case or one of the 44 other inputs checked directly (`Mathri.Asinh.F32.CR.Cells`): enclosures of `e^(±μ)` at the ends of the result's rounding cell bound `F(x)` inside the cell. Below the regions, `asinh x` rounds to `x` for `x ≤ 2^-13`, and `acosh 1 = 0`. The default build keeps the axioms, because the proofs cost minutes of kernel time.

The axiom of `atanhf` is proved there as well (`Mathri.TMD.atanhf_tmd_proved`, restated as `MathriTMD.atanhf_cr`), from the output side in the same way with `G = tanh`. The lanes `tanh μ` of each output binade are those of the series of `tanhf` ([sinhf.md](sinhf.md), `Mathri.LaneGeo.checkT`), checked against grid points; [`tools/gen_atanhf_cert.py`](../tools/gen_atanhf_cert.py) writes one region per binade from `2^-13` up to `atanh(1 - 2^-24) < 8.6644` (`Mathri.Asinh.F32.CR.AtanhCert`). The margin is `K·2^-60·tanh μ` with `K` from `2^11·(1 + 2^(e+1))`, since `|tanh F - tanh μ|` is at most `|F - μ|` and `μ ≤ (1 + μ)·tanh μ`. A flagged lane has exactly one binary32 number near it, which is a listed hard case or one of the 10 other inputs checked directly (`Mathri.Asinh.F32.CR.AtanhCells`): enclosures of `e^(2μ)` at the ends of the result's rounding cell bound `atanh x` inside the cell, as `tanh μ = 1 - 2/(e^(2μ) + 1)`. Below the regions, `atanh x` rounds to `x` for `x ≤ 2^-13`.

## Interval version

With FMA, `mathri_<f>_in` in round-to-nearest runs the kernels of the [fast paths of `cr`](#fast-paths-with-fma) and the neighbour test of [`Mathri/F32/Nbr.lean`](../Mathri/F32/Nbr.lean) (`Mathri/Asinh/F32/IN/Tab.lean`, `asInF_spec`, `acInF_spec`, `atInF_spec`; `IN/Gen.lean`): with the kernel's binary64 `y`, `w` half a binary32 unit of its binade less a share `δ`, the ends `(float)(y - w)` and `(float)(y + w)` are right when they are adjacent in one binade. `δ` covers the kernel's error, 2<sup>-12</sup> for `asinhf` and the small arguments, 2<sup>-10</sup> for `acoshf`, 2<sup>-9</sup> for `atanhf` from `2^-5` up (where `y` is the middle of the bracket of `LK`), and is the share of the inputs that fail. For `|x| ≥ 8`, where the cells of `cr` end, `asinhf_in` and `acoshf_in` take the kernel `LK` of [`logf_cr`](logf.md) on `|x| + √(x² ± 1)` in binary64, with `δ` = 2<sup>-12</sup> (`bigKer_spec` in `IN/Big.lean`; 2<sup>-38</sup> absolutely). The ends of the tiny inputs of `asinhf_in` and `atanhf_in` are in line, by integer arithmetic without a choice on the sign (`IN/TinyEnds.lean`). The inputs that fail and the special ones go to the program below, cold; it also runs in the other modes, behind a test of the mode, and without FMA it is the whole function. The fast path needs no axiom.

On the machine of [the half-angle kernel](#the-half-angle-kernel), TSC cycles, latency / throughput per element:

| | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| `mathri_asinhf_in` | 33.3 / 11.4 | 51.4 / 5.9 | 64.5 / 4.2 | 91.6 / 4.4 |
| before | 78.2 / 28.7 | 95.1 / 10.2 | 138.3 / 7.2 | 167.1 / 6.7 |
| `mathri_acoshf_in` | 32.2 / 10.6 | 46.2 / 4.3 | 57.8 / 3.1 | 81.7 / 2.9 |
| before | 66.0 / 23.2 | 81.2 / 7.9 | 116.4 / 5.5 | 142.2 / 5.5 |
| `mathri_atanhf_in` | 45.6 / 15.0 | 63.6 / 6.0 | 84.3 / 4.3 | 104.6 / 4.0 |
| before | 64.3 / 23.5 | 78.6 / 7.2 | 108.5 / 4.9 | 128.6 / 4.6 |

`mathri_asinhf_in`, `mathri_acoshf_in` and `mathri_atanhf_in` return strict enclosures `[lo, hi]` of their functions in every rounding mode (`AsinhSpec32In`, `AcoshSpec32In`, `AtanhSpec32In` in `Mathri/Asinh/Spec.lean`; theorems `Mathri.Asinh.cpAsInFn_spec`, `cpAcInFn_spec`, `cpAtInFn_spec`, instances in [`Mathri/Asinh/F32/IN/Inst.lean`](../Mathri/Asinh/F32/IN/Inst.lean)). They run the FMA-free [CellPoly](#cellpoly) kernels of `mathri_<f>_cr` (`Mathri.Asinh.F32.CR.CellPoly.Inst`), with no axiom beyond theirs (`Mathri.TMD.asinhf_cell`, `acoshf_cell`, `atanhf_cell`), and no rounding-mode guard (`Mathri.Registry.anyModesIn`): the kernel's binary64 `y`, or the binary64 listed for the word of `|x|` among the exceptions of the `cr` program, takes the sign of `x`, and its binary32 ends in the caller's mode come from `Mathri.F32.tail2IR` (one comparison and two selects). `y` lies strictly inside the rounding cell of `f(|x|)` by the `cr` axioms and the rational checks of the `cr` programs, so no input is listed beyond the `cr` exceptions (`cp_main_in` in `CellMain.lean`). The shells ([`Mathri/Asinh/F32/IN/CellFn.lean`](../Mathri/Asinh/F32/IN/CellFn.lean)) handle the rest. Below 2<sup>-12</sup> the ends need no kernel ([`Mathri/Real/HypTiny.lean`](../Mathri/Real/HypTiny.lean)):

- `arsinh x` lies strictly between `x` and its neighbour towards zero (`x - x³/2 ≤ arsinh x < x` for `x > 0`);
- `artanh x` lies strictly between `x` and its neighbour away from zero (`x < artanh x ≤ x + x³/2`, from `tanh s > s - s³/3`).

`±0` give `[x, x]`, `acoshf(1)` gives `[+0, +0]`, `±∞` give `[x, x]` (`asinhf`) and `[+∞, +∞]` (`acoshf`), `atanhf(±1)` gives `[±∞, ±∞]`, and every input outside the domain gives NaN.

## Directed rounding modes

`mathri_asinhf_p0`, `mathri_acoshf_p0`, `mathri_atanhf_p0` and their SPMD versions have no rounding-mode guard, with FMA or without: the programs and their FMA-free variants are faithful in every rounding mode (theorems `Mathri.Asinh.F32.P0.Inst.{asinhf,acoshf,atanhf}_p0_any` and `…_p0NoFma_any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Asinh/F32/AnyMode/` and `Mathri/Asinh/F32/P0/`). With FMA the binary64 `log2` kernel runs an FMA at each step of its polynomial (Estrin's scheme) and two in its low part (`l64fKerIR` in `Mathri/Asinh/F32/P0/Fn.lean`):

    q  = fma(w2, fma(w2, fma(wh, C7, C6), fma(wh, C5, C4)), fma(wh, C3, C2)),  w2 = wh·wh
    lo = fma(wh·(wh + (zl + zl)), q, fma(wh, cl, zl·C1h))

The FMA-free variants run the FMA-free kernel. In any mode either kernel is within `2^-47` of `log2 x` (`l64fKerM_spec`, `l64nKerM_spec`), and the rest of the proof takes the kernel as a parameter (`LKerOK`). Each binary64 operation rounds in the caller's mode and is bounded by twice its round-to-nearest error. Division and square root are bounded by `Mathri.F64.divM_spec` and `sqrtM_spec` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean), [`ModeSqrt.lean`](../Mathri/F64/ModeSqrt.lean)). The `log1p` step within `2^-30` relative, and every kernel within `2^-28` relative. The last rounding, to binary32, is `Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)).

In round-up, the old kernels of `asinhf` and `atanhf` lost accuracy below about `2^-65`, through a cancellation around `1 + 2^-52`. Below `2^-12` they now return `x` itself, which is `RN(f(x))` there.

On the M4, without FMA and with the rounding on the words in every mode, in round-to-nearest:
- `asinhf`: 27.9 / 6.0 with the guard, 28.4 / 6.1 without.
- `acoshf`: 22.5 / 5.3 with the guard, 25.2 / 5.8 without.
- `atanhf`: 23.7 / 5.5 with the guard, 24.4 / 5.6 without.
- The x16 versions go from about 2.6–3.0 to 3.2–3.5 ns per element.

In round-down the scalar functions were 28.5 / 6.3, 25.3 / 5.7 and 24.4 / 5.5, where the guard's mode switch cost 44.7 / 44.9, 40.0 / 40.7 and 40.9 / 41.6.

`mathri_<f>_cr` and its SPMD versions run the [CellPoly](#cellpoly) program in every mode, with no rounding-mode guard (`Mathri.Registry.crModes32`). The previous `mathri_<f>_cr` returned, in round-down, round-up and round-toward-zero, the end of `mathri_<f>_in` that the mode selects (`Mathri.Dir32.isRound`), after running its own program in round-to-nearest for the exception flags.

Their timings in each mode are in the table of [Timings](#timings).


## CellPoly

A one-polynomial `mathri_<f>_cr` for each function, after [cellpoly.md](cellpoly.md): one binary64 program with no rounding-mode guard whose result lies in the rounding cell of `F(x)` on the 25-bit grid (`Mathri.F32.g25`), so that its last conversion rounds as `F(x)` does in each of FloatLib's six modes. It is written by the generator (`tools/cellpoly`, `src/funcs/asinh.rs`) as `tools/cellpoly/generated/{asinhf,acoshf,atanhf}.c`. It is the library's `mathri_<f>_cr` and its SPMD versions in every mode (`Mathri.Registry.crModes32`, with the theorems `Mathri.Asinh.F32.CR.CellPoly.Inst.<f>_spec`).

On a Zen 5 (MinGW gcc 15, `-O2 -march=native -ffp-contract=off`), round-to-nearest, latency / throughput in ns, the previous program → CellPoly, the minimum of three alternating runs (two sets agree):

| | scalar | x4 | x8 | x16 |
|-|-|-|-|-|
| `asinhf` | 25.7 / 10.3 → 21.6 / 6.66 | 31.7 / 5.02 → 28.1 / 3.20 | 35.7 / 2.77 → 33.6 / 2.21 | 45.2 / 2.09 → 40.3 / 1.83 |
| `acoshf` | 20.1 / 8.36 → 16.9 / 4.80 | 28.0 / 4.32 → 22.1 / 2.26 | 31.6 / 2.42 → 26.5 / 1.62 | 42.5 / 1.90 → 34.9 / 1.52 |
| `atanhf` | – / 7.64 → – / 5.20 | 6.5 / 4.32 → 7.4 / 2.01 | 9.3 / 2.20 → 10.0 / 1.32 | 44.2 / 1.78 → 32.2 / 1.26 |

The benchmark's latency chain of the scalar `atanhf` does not measure the function (about 1 ns either way). Other builds loaded the machine; several cells' runs differ by more than 15%.

    asinh, atanh: |x| < 2^-12    (float)(x·(1 ∓ 2^-26))           exact; inside the cell next to x
    acosh: x = 1                 +0
    special words                NaN, ±inf, ±1 for atanh (±inf by division), x < 1 for acosh (NaN)
    |x| listed, an exception     (float)(±z), z the middle of the listed cell (perfect hash on |x|)
    otherwise:
      asinh  u = a + a²/(1 + √(1 + a²))      a = |x|, in the caller's mode
      acosh  u = t + √(t·(t + 2))            t = x - 1
      atanh  u = 2a/(1 - a), y·1/2 at the end
      v = 1 + u;  k = exponent of v;  j = its 7 leading fraction bits;  T = 2^k·t_j (low 45 bits cleared)
      r = ((u - (T - 1))·2^-k)·IT[j]         u - (T - 1) exact
      q = r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·(c6 + r·c7))     Estrin's scheme, no FMA
      y = (k·L2H + LH[j]) + ((k·L2L + LL[j]) + (r + q))           the first sum exact
      return (float)(±y)                     the sign of x before the rounding, in the caller's mode

Every operation rounds in the caller's mode, the conversion included. The 128-entry tables, for `t_j = 1 + j/128`: `IT[j] = RN(1/t_j)`, `LH[j] + LL[j] ≈ log t_j` with `LH[j]` a multiple of 2<sup>-44</sup>, and `L2H + L2L ≈ log 2` likewise. The generator's LP fits `c2 … c7` so that every input's `y`, computed in each of the six modes (by emulation), lies in its cell. It also keeps `|P(r) - (log(1 + r) - r)| ≤ 2^-54·|r| + 2^-66` at every input's `r` (`Hyp::bounds`), so that the polynomial stays within the a-priori bound of the proof; the LP alone moved it to 2<sup>-45</sup> relative. Estrin's scheme rather than Horner's (both without FMA) cuts the latency by about 15 cycles (atanhf, all four modes: 98.5 → 84 cycles, throughput 13.4 → 12.8); its rounding errors, as Horner's, stay below 2<sup>-56</sup>·|y|, as `|q| ≤ r²/2` with `|r| ≤ 2^-7`.

| | `asinhf` | `acoshf` | `atanhf` |
|---|---|---|---|
| inputs listed by the axiom (keyed on the absolute value) | 163 | 144 | 13 |
| of which exceptions | 13 | 12 | 0 |
| other inputs with `F(x)` within 2<sup>-48</sup>·F of the grid (none within 2<sup>-49</sup>) | 94 | 39 | 6 |

The listed inputs that are no exception are those where the program's `y` lies strictly inside the listed cell in all six modes; the C header lists them with their six `y`.

Each function was checked against the reference table (`tools/reftab.py`) on all 2<sup>32</sup> words in each of the hardware's four modes, bit for bit: 0 wrong. On the M4, latency / throughput in cycles (minimum of two alternating runs, `x` uniform in the timing ranges above; `tests/` has no bench for them yet, so these come from a scratch bench with the same method):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `asinhf` | 45.0 / 7.4 | 45.0 / 7.3 | 44.9 / 7.4 | 45.0 / 7.4 |
| `mathri_asinhf_cr` | 125 / 25.6 | 270 / 269 | 263 / 269 | 281 / 281 |
| CellPoly `asinhf` | 102 / 15.6 | 102 / 15.6 | 102 / 15.6 | 99.8 / 15.6 |
| Apple `acoshf` | 44.9 / 6.0 | 45.1 / 6.0 | 45.0 / 6.0 | 45.0 / 6.0 |
| `mathri_acoshf_cr` | 103 / 22.3 | 248 / 249 | 248 / 251 | 250 / 247 |
| CellPoly `acoshf` | 86.4 / 13.9 | 86.4 / 13.9 | 85.9 / 13.9 | 86.4 / 13.9 |
| Apple `atanhf` | 45.7 / 6.6 | 47.9 / 6.6 | 45.7 / 6.6 | 45.9 / 6.6 |
| `mathri_atanhf_cr` | 107 / 23.1 | 243 / 251 | 247 / 250 | 255 / 261 |
| CellPoly `atanhf` | 84.3 / 13.3 | 83.9 / 13.3 | 83.8 / 13.3 | 82.3 / 13.3 |

The scalar functions only, with FMA available but unused (the C has no FMA). The machine was loaded by other builds during these runs; the two runs of each cell agree within 3%, except the throughput of `mathri_asinhf_cr` in RN (25.6 and 28.1).

**The axioms** `Mathri.TMD.asinhf_cell`, `acoshf_cell` and `atanhf_cell` in [`Mathri/Asinh/F32/CR/CellPoly/TMD.lean`](../Mathri/Asinh/F32/CR/CellPoly/TMD.lean): on the main path (`2^-12 ≤ x` for `asinh`, `1 < x` for `acosh`, `2^-12 ≤ x < 1` for `atanh`), `F(x)` lies inside a cell of the 25-bit grid with a margin of 3·2<sup>-50</sup>·F, unless `x` is listed with its cell. [`tools/tmd_asinhf_cell.c`](../tools/tmd_asinhf_cell.c) `<f> 3 50` decided them with MPFR (a 64-bit filter, then 128-bit directed enclosures). The margin covers the proved error of `y`, at most 11.5·2<sup>-52</sup>·F in every mode (arguments 4, 5 and 3·2<sup>-52</sup> by the AnyMode lemmas, the logarithm 6.5·2<sup>-52</sup>·log(1 + u), `cpLog_spec`).

**The proof** (`Mathri/Asinh/F32/CR/CellPoly/`): `Inst.asinhf_spec m : AsinhSpec32RM m (asinhfFn.runM m)` (and `acoshf_spec`, `atanhf_spec`), the rounding of `F(x)` in each mode on every finite input of the domain with the ends of the family's promise, under the axiom alone; `asinhf_cr` (and the others) is the family's promise `.cr` from it.
- `Fn.lean`: the models (`cpAsinhF`, `cpAcoshF`, `cpAtanhF`) and the MathriIR programs, and that each program runs as its model in every mode (`cp*Fn_runM`).
- `Check.lean`: the rational checks of the exceptions (`z` inside the listed cell) and of the evaluated listed inputs.
- `Poly.lean`: `CPPolyOK`, the polynomial within 2<sup>-52</sup>·|r| of the Taylor polynomial of degree 14 of `log(1 + r) - r` on `[-2^-50, 2^-7 + 2^-50]`, and with the Taylor remainder, of `log(1 + r) - r` (`cpPoly_real`).
- `Tab.lean`: `cpWordsOK`, checked by the kernel: the coefficients are those of `CPPolyOK`; `L2H` and every `LH[j]` are multiples of 2<sup>-44</sup> below 1, `L2L` and `LL[j]` below 2<sup>-44</sup>; `L2H + L2L` and `LH[j] + LL[j]` within 2<sup>-80</sup> of `log 2` and `log(1 + j/128)` (enclosed by the series of `Mathri.Real.Log2`); `|(1 + j/128)·IT[j] - 1| ≤ 2^-53`.
- `Red.lean`, `RedM.lean`: the bits of `v = rnd(1 + u)` (`k`, `j`, `T`, `2^-k`), and the reduction in any mode (`cpRedM_spec`): with `1 + u = 2^k·(1 + j/128)·(1 + ρ)`, `-2^-52 ≤ ρ ≤ 2^-7`, `T - 1` rounds exactly for `k = 0` and within `2·2^-52·2^k` otherwise, `u - rnd(T - 1)` (Sterbenz) and the scaling by `2^-k` are exact, and `r` is within `3.1·2^-53·|ρ| + 1.001·eδ` of `ρ`.
- `Est.lean`: Estrin's evaluation (`cpPolyM_err`) and `s = r + q` within `2.1·2^-52·|r|` of `log(1 + r)` (`cpS_err`).
- `Ker.lean`, `KerReal.lean`: `L(u)` within `6.5·2^-52·log(1 + u)` of `log(1 + u)` in any mode, for `2^-13 ≤ u ≤ 2^130` (`cpLog_spec`): `k·L2H + LH[j]` is exact, the rest rounds three times; either `k = 0` and the error is relative to `ρ`, or `log(1 + u) ≥ 0.49`.
- `KerSpec.lean`: with the arguments, each kernel within `3·2^-50·F` of `F` (`cpKerAs_spec`, `cpKerAc_spec`, `cpKerAt_spec`), the axiom's margin.
- `Main.lean`: the exceptions around the rounded kernel round `±F` in every mode (`cp_main`), with `cpCover`: every listed input is an exception or evaluated.
- `Tiny.lean`: below 2<sup>-12</sup>, `x·(1 - 2^-27)` (`asinh`) and `x·(1 + 2^-26)` (`atanh`) are exact and lie in the cell of `F(x)` next to `|x|`.
- `Spec.lean`, `AsinhSpec.lean`, `AcoshSpec.lean`, `AtanhSpec.lean`, `Nearest.lean`: the promises in every mode (`AsinhSpec32RM` and the like), the special inputs, and round-to-nearest.
- `Inst.lean`, written by [`tools/gen_asinhf_cr.py`](../tools/gen_asinhf_cr.py) from the C: the words, exceptions and hashes; `<f>_poly` (`CPPolyOK` by FloatLib's `interval`; the module builds in about 2 minutes, nearly all of it these checks); `<f>_words` (`cpWordsOK`, about 6 s each in the kernel); the checks of the exceptions and of the evaluated listed inputs against the axioms; their `y` in the six modes by `float_decide`; `<f>_spec` and `<f>_cr`.

### With FMA

With FMA, `mathri_<f>_cr` and its SPMD versions run the same program with FMA in the logarithm (`Mathri.Asinh.F32.CR.CellPoly.FmaInst`; the FMA-free program above is the one of `-DMATHRI_NO_FMA`, `Mathri.Registry.crModes32NoFma`). The arguments, the reduction, the coefficients and the tables are unchanged; the last lines become

      s = fma(r2, fma(r4, fma(r, c7, c6), fma(r2, fma(r, c5, c4), fma(r, c3, c2))), r)    r2 = r·r, r4 = r2·r2
      y = fma(k, L2H, LH[j]) + (fma(k, L2L, LL[j]) + s)

`fma(k, L2H, LH[j])` is exact as `k·L2H + LH[j]` was (a multiple of 2<sup>-44</sup> below 2<sup>9</sup>); `fma(k, L2L, LL[j])` rounds once instead of twice. `s` is within `2.1·2^-52·|r|` of `log(1 + r)` as before (`cpSF_err` in `FmaEst.lean`), so `L(u)` keeps its bound `6.5·2^-52·log(1 + u)` (`cpLogF_spec` in `FmaKer.lean`) and the kernels theirs (`FmaKerSpec.lean`). The same listed inputs are exceptions (13, 12 and 0): every other listed input still has its six `y` inside its cell. `FmaFn.lean` holds the models and programs, `FmaAsinhSpec.lean`, `FmaAcoshSpec.lean` and `FmaAtanhSpec.lean` the promises (copies of the FMA-free ones), and `FmaInst.lean`, written by [`tools/gen_asinhf_cr_fma.py`](../tools/gen_asinhf_cr_fma.py), the instances: it reuses the words and their checks from `Inst.lean`, and computes the six `y` of each listed input by an exact emulation of the model (checked first against the C header's `y` of the FMA-free program).

In a scratch bench on the M4 (round-to-nearest, scalar, latency / throughput in cycles, the C of both programs in one build) the FMA program takes `asinhf` from 98 / 14.3 to 92 / 11.2, `acoshf` from 83 / 11.9 to 78 / 9.6 and `atanhf` from 82 / 12.6 to 77 / 9.8. Tried and not kept: a division-free `u` for `asinhf` (`a + (√(1 + a²) - 1)`, 4 cycles less latency, but the residual of the square root is not exact outside round-to-nearest), the sum `fma(r2, P, r + lo)` (no faster), and a polynomial arm for small `asinhf` arguments (latency −13%, no throughput gain).

### Fast paths with FMA

With FMA the scalar `mathri_<f>_cr` first runs a shorter kernel and tests whether its result decides the rounding in the caller's mode, as `mathri_logf_cr` does ([logf.md](logf.md#the-fast-path-with-fma)). Where it does not, and for the inputs no fast path takes, the program of [With FMA](#with-fma) runs as a cold function (`<f>_cr_slow`). The SPMD versions run that program alone. The fast paths need no axiom.

| | inputs | kernel | bracket |
|---|---|---|---|
| `asinhf` | `2^-4 ≤ |x| < 8` | degree 5 in `d = |x| - c`, 16 cells a binade | `r·(1 + 2^-37)` |
| | `2^-12 ≤ |x| < 2^-4` | the series to `x^9` | `r·(1 ± 2^-39)` |
| `acoshf` | `1 < x < 8` | `√(x - 1)` times degree 3 in `d = x - c`, 64 cells a binade | `r·(1 + 2^-35)` |
| `atanhf` | `2^-5 ≤ |x| < 1` | `LK` at `(1 + x)/(1 - x)`, `λ = 1/2` | `r + 2^-38` |
| | `2^-12 ≤ |x| < 2^-5` | the series to `x^9` | `r·(1 ± 2^-44)` |

The SPMD versions still run the previous program. The scalar function was also measured on a cloud x86 machine (Intel Xeon at 2.1 GHz with AVX-512, clang 18, `-O3 -march=native`), latency / throughput in ns, round-to-nearest, on the inputs of [timings.md](timings.md), the minimum of three runs (* runs that differ by more than 15%). Round-up, the one other mode measured, takes about the same time.

| | previous `_cr` | `_cr` | CORE-MATH |
|---|---|---|---|
| `asinhf` | 29.2 / 7.76 | 12.4 / 2.94 | 18.1 / 8.47 |
| `acoshf` | 24.3 / 5.91 | 10.6 / 2.19* | 19.2 / 9.34 |
| `atanhf` | 23.3 / 5.85 | 16.1 / 3.39* | 14.6 / 4.62 |

- **Cells.** The centre `c` of the cell of `x` comes from the word of `|x|`: its leading bits, with the next one set. `d` is exact. The polynomials are fitted to `(1 - ε)` times the function, `ε` half the bracket, so that `r` stays below it. The tables take 112 rows of 8 words (`asinhf`, 6 used) and 192 rows of 4 (`acoshf`).
- **The odd functions** compute with the sign of `x` and compare the words of the two ends (`bracketEqIR`), since the ends change sides with the sign.
- **`atanhf`** uses the kernel of the logarithms with the factor `1/2` in its words, `atanh x = log((1 + x)/(1 - x))/2`. The three roundings of the argument move the result by less than `2^-48`.

The proofs are in [`Mathri/Asinh/F32/CR/Tab/`](../Mathri/Asinh/F32/CR/Tab):

- `Chain`: a polynomial `T` near `arsinh` or `arcosh(1 + t)/√t` on a cell. The error is bounded through the derivative, an algebraic function of `x`, and carried from one cell to the next, so no value of the function is evaluated but the one at the start (`arsinh_cell`, `arcosh_cell`).
- `Check` (and `Mathri/Asinh/ZPoly.lean`): the same on integer polynomials, and the row of the table against `(1 - ε)·T` by the sum of its Chebyshev coefficients. The kernel of Lean evaluates it (`AsinhData.ok`, `AcoshData.ok`; the two modules are written by [`tools/gen_log32_cells.py`](../tools/gen_log32_cells.py), and nothing in them is trusted).
- `Row`, `Eval`, `Cell`: what the checks give for a row, the rounding errors of Estrin's scheme in any mode, and the cell of an input from its word.
- `Odd`: the two series. `Asinh`, `Acosh`, `Atanh`: the programs, and that they round correctly where the slow program does (`asShell_isRound`, `acShell_isRound`, `atShell_isRound`).
- `Gen`: `asinhf_spec`, `acoshf_spec` and `atanhf_spec` in every rounding mode.
