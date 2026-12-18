-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticLocalPairing
import Mathlib.Tactic

/-! # The quadratic subtraction defect is a product derivative
 The exact difference between the actual
Taylor removal and the actual local endpoint is a lattice total derivative.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The complete quadratic Taylor coefficient pairing at a free anchor. -/
@[expose] noncomputable def JetKernel.quadraticTaylorPairing
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    {R : ℝ} (α : Fin 2 → Fin 4) (φ : (i : Fin 2) → JetLowFunction R (α i)) (x : ℂ) : ℂ :=
  ∑ m : Fin 2 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 1,
    K.quadraticTrimCoefficient D k (fun i => (α i,m i)) (z.val 1) *
      jetTranslatedJetProduct φ m x z.val

/-- The complete relative quadratic coefficient pairing of a kernel. -/
@[expose] noncomputable def JetKernel.quadraticPinnedPairing
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {R : ℝ}
    (α : Fin 2 → Fin 4) (φ : (i : Fin 2) → JetLowFunction R (α i)) (x : ℂ) : ℂ :=
  ∑ m : Fin 2 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 1,
    K.value 2 (fun i => (α i,m i)) z.val * jetTranslatedJetProduct φ m x z.val

set_option backward.isDefEq.respectTransparency false in
/-- The exact source mass is its original zero-jet coefficient sum. -/
theorem JetKernel.localReadout_mass_lattice
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (s : ℝ) (hs : 0 < s) (w : Fin 2) :
    (s : ℂ) * (K.localReadout s).nu w =
      ∑' z : ℤ × ℤ, K.value 2 (jetQuadraticWord w JetMultiIndex.zero) ![0,z] := by
  rw [JetKernel.localReadout, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  rw [K.symbol_at_zero, jetQuadratic_tsum_to_lattice]
  have ha : (fun i => (jetQuadraticLabels w i,JetMultiIndex.zero)) = jetQuadraticWord w JetMultiIndex.zero := by
    funext i
    fin_cases i <;> rfl
  rw [ha]

set_option backward.isDefEq.respectTransparency false in
/-- The actual local endpoint's pinned pairing in canonical order. -/
theorem JetKernel.localize_quadratic_pinned_canonical
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients) (w : Fin 2)
    {R : ℝ} (φ : (i : Fin 2) → JetLowFunction R (jetQuadraticLabels w i)) (x : ℂ) :
    (JetKernel.localize p s l).quadraticPinnedPairing (jetQuadraticLabels w) φ x =
      (s : ℂ) * l.nu w * (φ 0).value x * (φ 1).value x +
        ∑ e : Fin 2, Complex.I * l.slope w e * (φ 0).value x *
          ((φ 1).jet (JetMultiIndex.unit e)).value x := by
  simp only [JetKernel.quadraticPinnedPairing,
    (JetKernel.localize_isOnsite p s l).quadratic_pinned_pairing]
  rw [JetKernel.localize_quadratic_zero_pairing]
  have hp (m : Fin 2 → JetMultiIndex) :
      jetTranslatedJetProduct φ m x 0 =
        ((φ 0).jet (m 0)).value x * ((φ 1).jet (m 1)).value x := by
    simp only [jetTranslatedJetProduct, Fin.prod_univ_two, Pi.zero_apply,
      Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
    have hz : x + (⟨0,0⟩ : ℂ) = x := by change x+0=x; exact add_zero x
    rw [hz]
  simp only [hp, Matrix.cons_val_zero, Matrix.cons_val_one, JetLowFunction.jet_zero]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro e _
    ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual local endpoint in reverse order differentiates the
first, white occurrence and carries the exterior sign. -/
theorem JetKernel.localize_quadratic_pinned_reverse
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients) (w : Fin 2)
    {R : ℝ} (φ : (i : Fin 2) → JetLowFunction R ((![jetWhiteLabel w,jetBlackLabel w] : Fin 2 → Fin 4) i)) (x : ℂ) :
    (JetKernel.localize p s l).quadraticPinnedPairing ![jetWhiteLabel w,jetBlackLabel w] φ x =
      -(s : ℂ) * l.nu w * (φ 0).value x * (φ 1).value x -
        ∑ e : Fin 2, Complex.I * l.slope w e *
          ((φ 0).jet (JetMultiIndex.unit e)).value x * (φ 1).value x := by
  simp only [JetKernel.quadraticPinnedPairing,
    (JetKernel.localize_isOnsite p s l).quadratic_pinned_pairing]
  rw [JetKernel.localize_quadratic_zero_pairing_reverse]
  have hp (m : Fin 2 → JetMultiIndex) :
      jetTranslatedJetProduct φ m x 0 =
        ((φ 0).jet (m 0)).value x * ((φ 1).jet (m 1)).value x := by
    simp only [jetTranslatedJetProduct, Fin.prod_univ_two, Pi.zero_apply,
      Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
    have hz : x + (⟨0,0⟩ : ℂ) = x := by change x+0=x; exact add_zero x
    rw [hz]
  simp only [hp, Matrix.cons_val_zero, Matrix.cons_val_one, JetLowFunction.jet_zero, Fin.sum_univ_two]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- In canonical order the full subtraction defect is exactly minus
the first-input-jet coefficient times the product derivative. -/
theorem JetKernel.FiniteAt.quadratic_canonical_subtraction_defect
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (w : Fin 2) (φ : (i : Fin 2) → JetLowFunction R (jetQuadraticLabels w i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    K.quadraticTaylorPairing D k (jetQuadraticLabels w) φ x -
      K.quadraticLowInputPairing (jetQuadraticLabels w) φ x +
      (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
        (jetQuadraticLabels w) φ x =
      -∑ e : Fin 2,
        (∑' z : ℤ × ℤ, K.value 2 ![(jetBlackLabel w,JetMultiIndex.unit e),
          (jetWhiteLabel w,JetMultiIndex.zero)] ![0,z]) *
            (((φ 0).jet (JetMultiIndex.unit e)).value x * (φ 1).value x +
              (φ 0).value x * ((φ 1).jet (JetMultiIndex.unit e)).value x) := by
  rw [JetKernel.quadraticTaylorPairing,
    hK.quadraticTrimCoefficient_pinned_subtraction hκ hρ hs (jetQuadraticLabels w) φ D k hd hR hchart x,
    JetKernel.localize_quadratic_pinned_canonical]
  rw [K.localReadout_mass_lattice (infraredScale D k)
    (div_pos D.dStar.property (by positivity)) w]
  have hv (e : Fin 2) :
      (K.localReadout (infraredScale D k)).slope w e =
      -Complex.I * (∑' z : ℤ × ℤ, K.value 2 (jetQuadraticWord w JetMultiIndex.zero) ![0,z] *
        (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) +
      Complex.I * (∑' z : ℤ × ℤ, K.value 2 ![(jetBlackLabel w,JetMultiIndex.unit e),
        (jetWhiteLabel w,JetMultiIndex.zero)] ![0,z]) -
      Complex.I * (∑' z : ℤ × ℤ, K.value 2 (jetQuadraticWord w (JetMultiIndex.unit e)) ![0,z]) := by
    have hh := hK.localReadout_slope_eq_three_terms hκ hρ hs w e
    rw [jetQuadratic_tsum_to_lattice (fun x => K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x *
      (jetMomentumCoordinate (rgIntegerDisplacement (x 1)) e : ℂ))] at hh
    simp_rw [jetQuadratic_tsum_to_lattice] at hh
    simpa only [JetKernel.localReadout, Matrix.cons_val_one, Matrix.cons_val_zero] using hh
  simp only [hv, Fin.sum_univ_two, jetQuadraticLabels, jetQuadraticWord,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  simp only [Complex.I_sq]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- In reverse order the same actual subtraction defect is a sum
of total product derivatives. Both original input-jet terms are retained. -/
theorem JetKernel.FiniteAt.quadratic_reverse_subtraction_defect
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (w : Fin 2) (φ : (i : Fin 2) → JetLowFunction R ((![jetWhiteLabel w,jetBlackLabel w] : Fin 2 → Fin 4) i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    K.quadraticTaylorPairing D k ![jetWhiteLabel w,jetBlackLabel w] φ x -
      K.quadraticLowInputPairing ![jetWhiteLabel w,jetBlackLabel w] φ x +
      (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
        ![jetWhiteLabel w,jetBlackLabel w] φ x =
      -∑ e : Fin 2,
        ((∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
            (jetBlackLabel w,JetMultiIndex.zero)] ![0,z] *
              (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) +
          (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
            (jetBlackLabel w,JetMultiIndex.unit e)] ![0,z])) *
            (((φ 0).jet (JetMultiIndex.unit e)).value x * (φ 1).value x +
              (φ 0).value x * ((φ 1).jet (JetMultiIndex.unit e)).value x) := by
  rw [JetKernel.quadraticTaylorPairing,
    hK.quadraticTrimCoefficient_pinned_subtraction hκ hρ hs ![jetWhiteLabel w,jetBlackLabel w] φ D k hd hR hchart x,
    JetKernel.localize_quadratic_pinned_reverse]
  rw [neg_mul, K.localReadout_mass_lattice (infraredScale D k)
    (div_pos D.dStar.property (by positivity)) w]
  have hv (e : Fin 2) := hK.localReadout_slope_reverse_three_terms hκ hρ hs w e
  have hv' (e : Fin 2) : (K.localReadout (infraredScale D k)).slope w e =
      -Complex.I * (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
        (jetBlackLabel w,JetMultiIndex.zero)] ![0,z] *
          (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) +
      Complex.I * (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.unit e),
        (jetBlackLabel w,JetMultiIndex.zero)] ![0,z]) -
      Complex.I * (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
        (jetBlackLabel w,JetMultiIndex.unit e)] ![0,z]) := by
    simpa only [JetKernel.localReadout] using hv e
  simp only [hv', Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    K.quadratic_reverse_tsum, jetQuadraticWord]
  ring_nf
  simp only [Complex.I_sq]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.localReadout_mass_lattice`

```lean
theorem JetKernel.localReadout_mass_lattice
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (s: ℝ) (hs: 0 < s) (w: Fin 2):
 (s: ℂ) * (K.localReadout s).nu w =
 ∑' z: ℤ × ℤ, K.value 2 (jetQuadraticWord w JetMultiIndex.zero) ![0,z]
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.localize_quadratic_pinned_canonical`

```lean
theorem JetKernel.localize_quadratic_pinned_canonical
 (p: Fin 2 → ℝ × ℝ) (s: ℝ) (l: JetLocalCoefficients) (w: Fin 2)
 {R: ℝ} (φ : (i: Fin 2) → JetLowFunction R (jetQuadraticLabels w i)) (x: ℂ):
 (JetKernel.localize p s l).quadraticPinnedPairing (jetQuadraticLabels w) φ x =
 (s: ℂ) * l.nu w * (φ 0).value x * (φ 1).value x +
 ∑ e: Fin 2, Complex.I * l.slope w e * (φ 0).value x *
 ((φ 1).jet (JetMultiIndex.unit e)).value x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.localize_quadratic_pinned_reverse`

```lean
theorem JetKernel.localize_quadratic_pinned_reverse
 (p: Fin 2 → ℝ × ℝ) (s: ℝ) (l: JetLocalCoefficients) (w: Fin 2)
 {R: ℝ} (φ : (i: Fin 2) → JetLowFunction R ((![jetWhiteLabel w,jetBlackLabel w]: Fin 2 → Fin 4) i)) (x: ℂ):
 (JetKernel.localize p s l).quadraticPinnedPairing ![jetWhiteLabel w,jetBlackLabel w] φ x =
 -(s: ℂ) * l.nu w * (φ 0).value x * (φ 1).value x -
 ∑ e: Fin 2, Complex.I * l.slope w e *
 ((φ 0).jet (JetMultiIndex.unit e)).value x * (φ 1).value x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadratic_canonical_subtraction_defect`

```lean
theorem JetKernel.FiniteAt.quadratic_canonical_subtraction_defect
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (w: Fin 2) (φ : (i: Fin 2) → JetLowFunction R (jetQuadraticLabels w i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi) (x: ℂ):
 K.quadraticTaylorPairing D k (jetQuadraticLabels w) φ x -
 K.quadraticLowInputPairing (jetQuadraticLabels w) φ x +
 (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
 (jetQuadraticLabels w) φ x =
 -∑ e: Fin 2,
 (∑' z: ℤ × ℤ, K.value 2 ![(jetBlackLabel w,JetMultiIndex.unit e),
 (jetWhiteLabel w,JetMultiIndex.zero)] ![0,z]) *
 (((φ 0).jet (JetMultiIndex.unit e)).value x * (φ 1).value x +
 (φ 0).value x * ((φ 1).jet (JetMultiIndex.unit e)).value x)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadratic_reverse_subtraction_defect`

```lean
theorem JetKernel.FiniteAt.quadratic_reverse_subtraction_defect
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (w: Fin 2) (φ : (i: Fin 2) → JetLowFunction R ((![jetWhiteLabel w,jetBlackLabel w]: Fin 2 → Fin 4) i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi) (x: ℂ):
 K.quadraticTaylorPairing D k ![jetWhiteLabel w,jetBlackLabel w] φ x -
 K.quadraticLowInputPairing ![jetWhiteLabel w,jetBlackLabel w] φ x +
 (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
 ![jetWhiteLabel w,jetBlackLabel w] φ x =
 -∑ e: Fin 2,
 ((∑' z: ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
 (jetBlackLabel w,JetMultiIndex.zero)] ![0,z] *
 (jetMomentumCoordinate (rgIntegerDisplacement z) e: ℂ)) +
 (∑' z: ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
 (jetBlackLabel w,JetMultiIndex.unit e)] ![0,z])) *
 (((φ 0).jet (JetMultiIndex.unit e)).value x * (φ 1).value x +
 (φ 0).value x * ((φ 1).jet (JetMultiIndex.unit e)).value x)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
