# Phase 0.5 스파이크 리포트: Lean 4 + FloatLib 커널 검증 비용

`MATHRI_V2.md` §6 Phase 0.5의 두 측정 항목을 실제 증명으로 수행한 결과. 결론부터: **Go**.
두 항목 모두 표준 공리 3개(`propext`, `Classical.choice`, `Quot.sound`)만으로 커널 검증을
통과했고, 커널 시간은 정리당 0.1–1.7 s 수준으로 병목이 아니다. 실제 비용은 커널이 아니라
**자동 생성된 roundoff 예산을 수치 경계로 바꾸는 접착 증명**에 있다.

## 환경

| 항목 | 값 |
|---|---|
| Lean | v4.36.0 |
| FloatLib | `lean-dojo/FloatLib@cae852a` (2026-12-03) |
| Mathlib | FloatLib manifest 고정본, `lake exe cache get` |
| 머신 | Apple Silicon, 10 코어 |
| FloatLib 전체 빌드 (1회) | 8 m 50 s wall (Mathlib는 캐시, 1회성) |
| import 기준선 | 빈 파일(`FloatLib.Tactic.Interval` import) 2.7 s wall |

재현: `cd spike && lake exe cache get && lake build` (증명서 생성 도구는 `../.venv`의
`mpmath`, `python-flint` 사용; 증명서는 커밋된 `MathriSpike/certs/*`).

## 측정 항목 1 — f64 13차 sin 근사 오차 정리

**대상**: fdlibm `__kernel_sin`의 S1..S6 (binary64 워드 그대로, `S_words`로 커널이 디코딩 확인).

```lean
theorem approx_error (x : ℝ) (hx : |x| ≤ Real.pi / 4) :
    |P x - Real.sin x| ≤ 3.49e-18 * |x|          -- ≈ 2^-57.99, 상대오차
```

**증명 경로 (서브디비전 없음)**: `P(x) − sin x = x·q(x²) + (T₂₁(x) − sin x)`

1. Lagrange 잉여항 `|sin x − T₂₁(x)| ≤ |x|²²/22!` (Mathlib `taylor_mean_remainder_lagrange_iteratedDeriv`,
   `SinTaylor.lean` 29줄, 모든 실수 x에서 성립).
2. `q`는 t = x²에 대한 10차 유리계수 다항식 — 대수 항등식은 `simp; ring`.
3. `∀ t ∈ [0, 0.7854²], |q(t)| ≤ 3.489e-18`를 `interval`의 **계수 경로**(`Coeff.power_sos`)로
   증명: 하한·상한 각 1개의 SOS 증명서(FloatLib `scripts/coeff_cert.py`, 비신뢰, 0.2 s).

| 지표 | 값 |
|---|---|
| 리프 수 | **측당 1개 (총 2개)** — v1은 동급 증명서에 65,536 리프 |
| 커널 type checking (파일 전체) | 94 ms |
| 증명 시간 (파일 wall − import 기준선) | ~1.0 s (3.7 s − 2.7 s) |
| `q_bound` (`interval` 단독) | ~0.13 s |
| 증명 LOC | 87 (데이터 포함) + 공유 Taylor 보조정리 29 |

**부산물 — fdlibm 주석의 오류**: `k_sin.c`의 "`|sin(x)/x − P(x)/x| ≤ 2^-58`" 주장은 거짓이다.
실제 최대는 x ≈ 0.765446에서 2^-57.994 (3.4837e-18 > 2^-58 = 3.4694e-18). 반례를 커널이
검증한 정리 `fdlibm_claim_false`로 남겼다 (해당 점에서 `interval (degree := 40)`로 sin 포위).
실용상 영향은 없지만, "출처 주석의 오차 상계를 믿지 않고 증명한다"는 v2 방침의 근거 사례다.

## 측정 항목 2 — f32 T2 커널(mod π 7차) roundoff 정리

**커널** (C의 `fmaf` 그대로, `-ffp-contract=off` 가정):
```
r2 = r*r;  p = fma(r2, c7, c5);  p = fma(r2, p, c3);  y = fma(r2*r, p, r)
```
계수는 [-π/2, π/2] 상대오차 Remez 후 binary32 최근접 반올림 (`tools/remez_sin_odd.py`).

```lean
theorem roundoff_error (r : Binary32) (hr : isFinite r) (hx : |x| ≤ 1.5708) (hlo : 2^-60 ≤ |x|) :
    |toReal (kernel r) - P x| ≤ 4 / 2^24 * |x|           -- x = toReal r
theorem total_error ... (hx : |x| ≤ π/2) : |toReal (kernel r) - sin x| ≤ 1.3e-6 * |x|
```

**증명 구성**:
- `roundoff closed theorem`로 커널 전체의 닫힌 형식 예산 생성(전제: 중간값 유한성),
  `roundoff mixed theorem`을 부분 프로그램 5개에 적용해 유한성과 중간값 크기 상계 확보.
  전제(실수 범위 조건)는 전부 `interval (depth := 0)`로 자동 방출.
- 예산을 `main(x) + underflow(x, 중간값)`으로 갈라 `main ≤ 3.99u|x|`는
  `interval (depth := 80) (precision := 200)`, `underflow ≤ 0.01u|x|`는 depth 0.

| 지표 | 값 |
|---|---|
| 정리 생성 (`roundoff` 명령 6회) | 합계 < 1 s |
| 리프 수 (서브디비전) | 부호당 ~65, 총 ~130, 최대 깊이 60 (Python으로 동일 이분 규칙 재현해 추정) |
| 커널 type checking (파일 전체) | 1.67 s |
| 증명 시간 (파일 wall − import 기준선) | ~4.4 s (7.2 s − 2.7 s) |
| 증명 LOC | 128 (매크로 2개, 보조정리 3개 포함) |

## 판단 (Go/No-Go 게이트)

**Go.** 커널 성능은 Phase 1–3 일정의 제약이 아니다.

- 근사 오차: Taylor 다항식 + SOS 계수 경로로 **서브디비전이 사라진다**. v1의 65,536-리프
  문제는 구조적으로 해소. 별도 "Taylor model 보조정리" 라이브러리는 불필요하고, 실수 x용
  Lagrange 보조정리 1개(29줄)면 충분했다. 증명서 크기는 다항식 차수에만 의존.
- Roundoff: FloatLib의 `roundoff`가 FMA Horner를 그대로 읽고, 정리 생성은 1초 미만.
  남는 것은 생성된 예산(수십 개의 `have`)을 `K·|x|` 꼴로 바꾸는 접착 작업.

## Phase 1에 넘길 발견 사항

1. **설계 표 수정 필요 (§4.1 T2)**: mod π **7차는 T2(p ≤ 3)를 만족하지 못한다**. 계수 반올림 후
   상대 근사오차 2^-19.77, 출력 ulp로는 최악 18.7 ulp(x → π/2에서 sin x가 1 바로 아래라
   ulp = 2^-24)로 p = 5(T3)에 해당. 9차는 근사오차 최악 0.16 ulp로 여유가 크지만, roundoff 포함 T2 충족 여부는 항목 2의
   ULP 기준 정리로 확인해야 한다(아래 2번).
2. **ULP 기준 진술**: 이번 정리들은 `|x|` 상대 오차다. `|x| ≤ (π/2)|sin x|` 변환에서 π/2배를
   잃어 7차 커널 end-to-end 경계가 ~34 ulp로 나온다(실제 근사오차 18.7 ulp + roundoff보다 느슨함). Phase 1은 `|sin x|`(또는 출력 ulp) 기준
   정리를 직접 세워야 한다 (q를 sin(x)/x 하한으로 나누는 형태 또는 mixed 예산 사용).
3. **`roundoff` 사용상 마찰** (모두 우회했으나 MathriIR 방출기가 처리해야 할 것):
   - closed 모드는 `ofNatBits` 상수를 읽지 못함 → 계수를 입력으로 받는 일반형 + 인스턴스화.
   - closed 정리는 중간값 유한성을 전제로 요구 → 부분 프로그램별 mixed 정리로 공급.
   - `interval` 서브디비전은 "가장 넓은 좌표"를 쪼갬 → 보조 변수가 있으면 깊이를 낭비. 예산을
     주항/언더플로항으로 구문적으로 갈라야 통과.
   - 언더플로 절대항(η) 때문에 순수 상대 경계는 `|x| ≥ 2^-60` 하한이 필요. 아주 작은 입력은
     어차피 `|r| < 2^-k → return r` 분기로 보내므로 그 분기의 별도 정리로 처리하면 됨.
   - closed 예산은 비관적: π/2에서 3.85u|x|. 정밀도가 빡빡한 tier(p = 0, -1)에는 mixed
     (참조값 상대) 예산 쪽이 필요할 수 있음.
   - 큰 생성 정리에 `maxRecDepth` 상향 필요.
   → 결론: 커널당 ~100 LOC의 접착 증명은 **MathriIR 수준 전술/매크로로 자동화**해야 한다
     (이번 `norm32`/`range32` 매크로가 그 원형).
4. **증명서 도구**: `coeff_cert.py`는 기본 `--bits 128`에서 flint 반올림이 실패(예외)했다.
   2^-58급 경계에는 `--bits 256` 이상 필요. 비신뢰 도구이므로 안전성 문제는 아님.
5. **아직 측정하지 않은 위험**: 테이블 기반 축소(`CR_TAB128` 256 엔트리 — 엔트리별 증명서 또는
   일괄 검사 비용), Payne-Hanek(`BitVec`/`bv_decide`), Cody–Waite 축소 오차, f64 roundoff
   (예산 구조는 같으므로 f32와 비슷할 것으로 예상하나 미확인).

## 파일

| 파일 | 내용 |
|---|---|
| `MathriSpike/SinTaylor.lean` | 실수 x용 sin Lagrange 잉여항 |
| `MathriSpike/Sin13Approx.lean` | 항목 1 + binary64 워드 연결 + fdlibm 주장 반증 |
| `MathriSpike/SinT2Approx.lean` | f32 7차 커널의 근사 오차 (Layer 1) |
| `MathriSpike/SinT2Roundoff.lean` | 항목 2 + end-to-end `total_error` |
| `MathriSpike/certs/` | 잔차 다항식 계수와 SOS 증명서 (비신뢰 생성, 커널 검사) |
| `tools/sin_residual.py`, `tools/remez_sin_odd.py` | 비신뢰 합성 도구 |
