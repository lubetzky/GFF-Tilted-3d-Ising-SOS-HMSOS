-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeSquareInstance
public import TiltedIsing.Impl.RG.ReferenceTwoEdgeNormalization
import TiltedIsing.Impl.Grassmann.Wick
import Mathlib.Tactic

/-!
# GMT20's finite-volume Ward and two-edge observables on a general period lattice

The transfer of `GMT20FiniteWardObservables.lean` (GMT20 (4.3), (4.6)–(4.12), (4.15)) and
`ReferenceTwoEdgeNormalization.lean` (GMT20 (4.10), (4.15)–(4.16)) from the square torus to the
generic carrier and the lattice model on `ℝ²/Bℤ²`.

Every object is defined once on a carrier datum `D`, with the mode momentum map `q` (the field
phases `e^{±i⟨Mq_k, x⟩}`), the periodic momentum map `pm` (the sampling of the potential's Fourier
transform) and the real torus area `vol` (the factor `|Λ|/(Z√Δ)` of (4.6)) as parameters. The
lattice objects are the instance `D = referenceLatticeDatum χ B hB N`, `q_k = 2πB^{-T}(k+½)`,
`pm(p) = 2πB^{-T}p`, `vol = |det B|`; the square objects are, by `rfl`, the instance at the square
datum, `q_k = 2π(k+½)/L`, `pm(p) = 2πp/L`, `vol = L²` (`…_eq_carrier`); hence at `B = L • 1` the
lattice objects ARE the square objects (`…_smul_one_eq`). The shape-free objects of
`ReferenceTwoEdgeNormalization.lean` (`referenceTwoEdgePhysicalDispersion`, `referenceTwoEdgePhi`,
`referenceTwoEdgeTau`, `referenceTwoEdgeNu`) involve no torus and are used unchanged.

The two-edge cutoff limit (4.16) is taken along the dilations `B = L • B₀` of a fixed shape `B₀`
(`ReferenceLatticeTwoEdgeCutoffLimit`); at `B₀ = 1` and the honeycomb profile it is the square
statement `ReferenceTwoEdgeCutoffLimit` (`referenceLatticeTwoEdgeCutoffLimit_one_iff`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical
open Filter
open TiltedIsing.Impl.Grassmann
open scoped BigOperators Topology

/-! ### Carrier-level definitions -/

/-- GMT20 (4.6): the diagonal mode covariance `|Λ|/(Z√Δ) · m_ω(k)`. -/
noncomputable def referenceLatticeCarrierGMT20WardModeCovariance (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (vol : ℝ) (i : ReferenceLatticeCarrierFieldMode D) : ℂ :=
  ((vol / (P.wavefunction.val * Real.sqrt P.discriminant.val) : ℝ) : ℂ) * D.multiplier i.1 i.2

theorem referenceLatticeCarrierGMT20WardModeCovariance_ne_zero (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) {vol : ℝ} (hvol : vol ≠ 0)
    (i : ReferenceLatticeCarrierFieldMode D) :
    referenceLatticeCarrierGMT20WardModeCovariance P D vol i ≠ 0 := by
  have hZ := P.wavefunction.property
  have hΔ := Real.sqrt_pos.mpr P.discriminant.property
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hvol (by positivity)))
    (D.multiplier_ne_zero i.1 i.2)

/-- The inverse of the finite Fourier covariance, in paired Berezin coordinates. -/
noncomputable def referenceLatticeCarrierGMT20WardGaussianKernel (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (vol : ℝ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) ℂ :=
  Matrix.diagonal (fun i => (referenceLatticeCarrierGMT20WardModeCovariance P D vol
    (referenceLatticeCarrierDecode D i))⁻¹)

theorem referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum) {vol : ℝ} (hvol : vol ≠ 0) :
    (referenceLatticeCarrierGMT20WardGaussianKernel P D vol).det ≠ 0 := by
  rw [referenceLatticeCarrierGMT20WardGaussianKernel, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    inv_ne_zero (referenceLatticeCarrierGMT20WardModeCovariance_ne_zero P D hvol _)

/-- The pair expectations realize GMT20 (4.3). -/
theorem referenceLatticeCarrierGMT20WardGaussianExpectation_pair (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) {vol : ℝ} (hvol : vol ≠ 0)
    (i j : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    gaussianExpectation (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
      (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol) (pair i j) =
      if j = i then
        referenceLatticeCarrierGMT20WardModeCovariance P D vol (referenceLatticeCarrierDecode D i)
      else 0 := by
  rw [gaussianExpectation_pair, referenceLatticeCarrierGMT20WardGaussianKernel,
    Matrix.inv_diagonal]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, Matrix.diagonal_apply_eq]
    let v := fun i => (referenceLatticeCarrierGMT20WardModeCovariance P D vol
      (referenceLatticeCarrierDecode D i))⁻¹
    have hu : IsUnit v := Pi.isUnit_iff.mpr fun a => isUnit_iff_ne_zero.mpr
      (inv_ne_zero (referenceLatticeCarrierGMT20WardModeCovariance_ne_zero P D hvol _))
    have hv := congrFun (Ring.inverse_mul_cancel v hu) i
    change Ring.inverse v i * v i = 1 at hv
    exact (mul_inv_eq_iff_eq_mul₀
      (referenceLatticeCarrierGMT20WardModeCovariance_ne_zero P D hvol _)).mp hv |>.trans
        (one_mul _)
  · simp [h]

/-- The position fields `|Λ|⁻¹ Σ e^{±i⟨Mq_k, x⟩} ψ_k` of GMT20 (4.7). -/
noncomputable def referenceLatticeCarrierGMT20WardField (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (q : ℤ × ℤ → ℝ × ℝ) (plus chirality : Bool)
    (x : ℝ × ℝ) : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  ∑ i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)),
    let a := referenceLatticeCarrierDecode D i
    let k := P.momentumChart (q a.2.val)
    if a.1 = chirality then
      (D.volume⁻¹ * Complex.exp
        ((if plus then Complex.I else -Complex.I) * (momentumPairing k x : ℂ))) •
        (if plus then psiW i else psiB i)
    else 0

/-- The interaction `V(√Z ψ)` with the potential's Fourier transform sampled at `pm(p)`. -/
noncomputable def referenceLatticeCarrierGMT20WardInteraction (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (pm : ℤ × ℤ → ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  referenceLatticeCarrierInteraction D (P.bareQuartic * P.wavefunction.val ^ 2 : ℝ)
    (fun p => P.adaptedPotentialFourier (pm p))

theorem referenceLatticeCarrierGMT20WardInteraction_even_zeroScalar
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum) (pm : ℤ × ℤ → ℝ × ℝ) :
    GrassmannEven (referenceLatticeCarrierGMT20WardInteraction P D pm) ∧
      grassmannScalarPart _ (referenceLatticeCarrierGMT20WardInteraction P D pm) = 0 :=
  referenceLatticeCarrierInteraction_even_zeroScalar D _ _

/-- The unnormalized interacting insertion. -/
noncomputable def referenceLatticeCarrierGMT20WardInsertion (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (A : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) : ℂ :=
  gaussianExpectation (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
    (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)
    (grassmannExp (referenceLatticeCarrierGMT20WardInteraction P D pm)
      (referenceLatticeCarrierGMT20WardInteraction_even_zeroScalar P D pm).1
      (referenceLatticeCarrierGMT20WardInteraction_even_zeroScalar P D pm).2 * A)

/-- The fermion two-point function of (4.15). -/
noncomputable def referenceLatticeCarrierGMT20WardTwoPoint (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (q pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (_hZ : referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol 1 ≠ 0)
    (chirality : Bool) (x y : ℝ × ℝ) : ℂ :=
  referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol
    (referenceLatticeCarrierGMT20WardField P D q false chirality x *
      referenceLatticeCarrierGMT20WardField P D q true chirality y) /
    referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol 1

/-- The connected density vertex of (4.15). -/
noncomputable def referenceLatticeCarrierGMT20WardDensityVertex (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (q pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (_hZ : referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol 1 ≠ 0)
    (densityChirality fermionChirality : Bool) (x y z : ℝ × ℝ) : ℂ :=
  let ρ := referenceLatticeCarrierGMT20WardField P D q true densityChirality x *
    referenceLatticeCarrierGMT20WardField P D q false densityChirality x
  let F := referenceLatticeCarrierGMT20WardField P D q false fermionChirality y *
    referenceLatticeCarrierGMT20WardField P D q true fermionChirality z
  let W := referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol
  W (ρ * F) / W 1 - W ρ * W F / (W 1) ^ 2

/-- The ordered bilinear of GMT20 (4.10). -/
noncomputable def referenceLatticeCarrierTwoEdgeBilinear (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (q : ℤ × ℤ → ℝ × ℝ) (mass chirality : Bool)
    (x : ℝ × ℝ) : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  referenceLatticeCarrierGMT20WardField P D q true chirality x *
    referenceLatticeCarrierGMT20WardField P D q false (if mass then !chirality else chirality) x

/-- The connected two-edge coefficient of (4.15). -/
noncomputable def referenceLatticeCarrierTwoEdgeCovariance (P : GMT20WardTorusParameters)
    (D : ReferenceLatticeCarrierDatum) (q pm : ℤ × ℤ → ℝ × ℝ) (vol : ℝ) (hvol : vol ≠ 0)
    (mass chirality otherChirality : Bool) (x : ℝ × ℝ) : ℂ :=
  let A := referenceLatticeCarrierTwoEdgeBilinear P D q mass chirality x
  let B := referenceLatticeCarrierTwoEdgeBilinear P D q mass otherChirality 0
  let W := referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol
  W (A * B) / W 1 - W A * W B / (W 1) ^ 2

/-! ### Congruence in the carrier data -/

theorem referenceLatticeCarrierGMT20WardInsertion_one_congr (P : GMT20WardTorusParameters)
    {D D' : ReferenceLatticeCarrierDatum} (hD : D = D') {pm pm' : ℤ × ℤ → ℝ × ℝ}
    (hpm : pm = pm') {vol vol' : ℝ} (hv : vol = vol') (hvol : vol ≠ 0) (hvol' : vol' ≠ 0) :
    referenceLatticeCarrierGMT20WardInsertion P D pm vol hvol 1 =
      referenceLatticeCarrierGMT20WardInsertion P D' pm' vol' hvol' 1 := by
  subst hD hpm hv
  rfl

theorem referenceLatticeCarrierTwoEdgeCovariance_congr (P : GMT20WardTorusParameters)
    {D D' : ReferenceLatticeCarrierDatum} (hD : D = D') {q q' pm pm' : ℤ × ℤ → ℝ × ℝ}
    (hq : q = q') (hpm : pm = pm') {vol vol' : ℝ} (hv : vol = vol') (hvol : vol ≠ 0)
    (hvol' : vol' ≠ 0) (mass chirality otherChirality : Bool) (x : ℝ × ℝ) :
    referenceLatticeCarrierTwoEdgeCovariance P D q pm vol hvol mass chirality otherChirality x =
      referenceLatticeCarrierTwoEdgeCovariance P D' q' pm' vol' hvol' mass chirality
        otherChirality x := by
  subst hD hq hpm hv
  rfl

theorem referenceLatticeCarrierGMT20WardField_congr (P : GMT20WardTorusParameters)
    {D D' : ReferenceLatticeCarrierDatum} (hD : D = D') {q q' : ℤ × ℤ → ℝ × ℝ} (hq : q = q')
    (plus chirality : Bool) (x : ℝ × ℝ) :
    HEq (referenceLatticeCarrierGMT20WardField P D q plus chirality x)
      (referenceLatticeCarrierGMT20WardField P D' q' plus chirality x) := by
  subst hD hq
  rfl

theorem referenceLatticeCarrierGMT20WardInteraction_congr (P : GMT20WardTorusParameters)
    {D D' : ReferenceLatticeCarrierDatum} (hD : D = D') {pm pm' : ℤ × ℤ → ℝ × ℝ}
    (hpm : pm = pm') :
    HEq (referenceLatticeCarrierGMT20WardInteraction P D pm)
      (referenceLatticeCarrierGMT20WardInteraction P D' pm') := by
  subst hD hpm
  rfl

theorem referenceLatticeCarrierGMT20WardGaussianKernel_congr (P : GMT20WardTorusParameters)
    {D D' : ReferenceLatticeCarrierDatum} (hD : D = D') {vol vol' : ℝ} (hv : vol = vol') :
    HEq (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
      (referenceLatticeCarrierGMT20WardGaussianKernel P D' vol') := by
  subst hD hv
  rfl

/-! ### The square objects are the carrier objects at the square datum -/

/-- The square periodic momentum map `p ↦ 2πp/L`. -/
noncomputable def referenceLatticeSquarePeriodicMomentum (L : ℝ) (p : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi / L) • ((p.1 : ℝ), (p.2 : ℝ))

theorem gmt20WardModeCovariance_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (i : ReferenceDensityTorusFieldMode L hL N) :
    gmt20WardModeCovariance P L hL N i =
      referenceLatticeCarrierGMT20WardModeCovariance P (referenceLatticeSquareDatum L hL N)
        (L ^ 2) i := rfl

theorem gmt20WardGaussianKernel_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) :
    gmt20WardGaussianKernel P L hL N =
      referenceLatticeCarrierGMT20WardGaussianKernel P (referenceLatticeSquareDatum L hL N)
        (L ^ 2) := rfl

theorem gmt20WardField_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (plus chirality : Bool) (x : ℝ × ℝ) :
    gmt20WardField P L hL N plus chirality x =
      referenceLatticeCarrierGMT20WardField P (referenceLatticeSquareDatum L hL N)
        (referenceDensityPhysicalModeMomentum L) plus chirality x := rfl

theorem gmt20WardInteraction_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) :
    gmt20WardInteraction P L hL N =
      referenceLatticeCarrierGMT20WardInteraction P (referenceLatticeSquareDatum L hL N)
        (referenceLatticeSquarePeriodicMomentum L) := rfl

theorem gmt20WardInsertion_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (A : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    gmt20WardInsertion P L hL N A =
      referenceLatticeCarrierGMT20WardInsertion P (referenceLatticeSquareDatum L hL N)
        (referenceLatticeSquarePeriodicMomentum L) (L ^ 2) (pow_ne_zero 2 hL.ne') A := rfl

theorem gmt20WardTwoPoint_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (hZ : gmt20WardInsertion P L hL N 1 ≠ 0) (chirality : Bool) (x y : ℝ × ℝ) :
    gmt20WardTwoPoint P L hL N hZ chirality x y =
      referenceLatticeCarrierGMT20WardTwoPoint P (referenceLatticeSquareDatum L hL N)
        (referenceDensityPhysicalModeMomentum L) (referenceLatticeSquarePeriodicMomentum L)
        (L ^ 2) (pow_ne_zero 2 hL.ne') hZ chirality x y := rfl

theorem gmt20WardDensityVertex_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (hZ : gmt20WardInsertion P L hL N 1 ≠ 0) (ρχ fχ : Bool) (x y z : ℝ × ℝ) :
    gmt20WardDensityVertex P L hL N hZ ρχ fχ x y z =
      referenceLatticeCarrierGMT20WardDensityVertex P (referenceLatticeSquareDatum L hL N)
        (referenceDensityPhysicalModeMomentum L) (referenceLatticeSquarePeriodicMomentum L)
        (L ^ 2) (pow_ne_zero 2 hL.ne') hZ ρχ fχ x y z := rfl

theorem referenceTwoEdgeBilinear_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (mass chirality : Bool) (x : ℝ × ℝ) :
    referenceTwoEdgeBilinear P L hL N mass chirality x =
      referenceLatticeCarrierTwoEdgeBilinear P (referenceLatticeSquareDatum L hL N)
        (referenceDensityPhysicalModeMomentum L) mass chirality x := rfl

theorem referenceTwoEdgeCovariance_eq_carrier (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (mass chirality otherChirality : Bool) (x : ℝ × ℝ) :
    referenceTwoEdgeCovariance P L hL N mass chirality otherChirality x =
      referenceLatticeCarrierTwoEdgeCovariance P (referenceLatticeSquareDatum L hL N)
        (referenceDensityPhysicalModeMomentum L) (referenceLatticeSquarePeriodicMomentum L)
        (L ^ 2) (pow_ne_zero 2 hL.ne') mass chirality otherChirality x := rfl

/-! ### The lattice instance on `ℝ²/Bℤ²` -/

/-- GMT20 (4.6) on `ℝ²/Bℤ²`: `|det B|/(Z√Δ) · χ(2^{-N}q_k)/D_ω(q_k)`. -/
noncomputable def referenceLatticeGMT20WardModeCovariance (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (i : ReferenceLatticeTorusFieldMode χ B hB N) : ℂ :=
  referenceLatticeCarrierGMT20WardModeCovariance P (referenceLatticeDatum χ B hB N)
    (referenceLatticeVolume B) i

noncomputable def referenceLatticeGMT20WardGaussianKernel (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)))
      (Fin (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) ℂ :=
  referenceLatticeCarrierGMT20WardGaussianKernel P (referenceLatticeDatum χ B hB N)
    (referenceLatticeVolume B)

/-- The position fields on `ℝ²/Bℤ²`, with phases `e^{±i⟨Mq_k, x⟩}`, `q_k = 2πB^{-T}(k+½)`. -/
noncomputable def referenceLatticeGMT20WardField (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (plus chirality : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierGMT20WardField P (referenceLatticeDatum χ B hB N)
    (referenceLatticeModeMomentum B) plus chirality x

/-- The interaction on `ℝ²/Bℤ²`, the potential sampled at `2πB^{-T}p`. -/
noncomputable def referenceLatticeGMT20WardInteraction (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) :
    Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierGMT20WardInteraction P (referenceLatticeDatum χ B hB N)
    (referenceLatticePeriodicMomentum B)

noncomputable def referenceLatticeGMT20WardInsertion (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (A : Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N))) : ℂ :=
  referenceLatticeCarrierGMT20WardInsertion P (referenceLatticeDatum χ B hB N)
    (referenceLatticePeriodicMomentum B) (referenceLatticeVolume B)
    (referenceLatticeVolume_pos B hB).ne' A

noncomputable def referenceLatticeGMT20WardTwoPoint (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (hZ : referenceLatticeGMT20WardInsertion P χ B hB N 1 ≠ 0) (chirality : Bool)
    (x y : ℝ × ℝ) : ℂ :=
  referenceLatticeCarrierGMT20WardTwoPoint P (referenceLatticeDatum χ B hB N)
    (referenceLatticeModeMomentum B) (referenceLatticePeriodicMomentum B)
    (referenceLatticeVolume B) (referenceLatticeVolume_pos B hB).ne' hZ chirality x y

noncomputable def referenceLatticeGMT20WardDensityVertex (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (hZ : referenceLatticeGMT20WardInsertion P χ B hB N 1 ≠ 0)
    (densityChirality fermionChirality : Bool) (x y z : ℝ × ℝ) : ℂ :=
  referenceLatticeCarrierGMT20WardDensityVertex P (referenceLatticeDatum χ B hB N)
    (referenceLatticeModeMomentum B) (referenceLatticePeriodicMomentum B)
    (referenceLatticeVolume B) (referenceLatticeVolume_pos B hB).ne' hZ densityChirality
    fermionChirality x y z

noncomputable def referenceLatticeTwoEdgeBilinear (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (mass chirality : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceLatticeTorusFieldMode χ B hB N)) :=
  referenceLatticeCarrierTwoEdgeBilinear P (referenceLatticeDatum χ B hB N)
    (referenceLatticeModeMomentum B) mass chirality x

/-- The connected two-edge coefficient (4.15) on `ℝ²/Bℤ²`. -/
noncomputable def referenceLatticeTwoEdgeCovariance (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (mass chirality otherChirality : Bool) (x : ℝ × ℝ) : ℂ :=
  referenceLatticeCarrierTwoEdgeCovariance P (referenceLatticeDatum χ B hB N)
    (referenceLatticeModeMomentum B) (referenceLatticePeriodicMomentum B)
    (referenceLatticeVolume B) (referenceLatticeVolume_pos B hB).ne' mass chirality
    otherChirality x

/-- The density bilinear is the ordered density pair. -/
theorem referenceLatticeTwoEdgeBilinear_density (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (chirality : Bool) (x : ℝ × ℝ) :
    referenceLatticeTwoEdgeBilinear P χ B hB N false chirality x =
      referenceLatticeGMT20WardField P χ B hB N true chirality x *
        referenceLatticeGMT20WardField P χ B hB N false chirality x := rfl

/-- **GMT20 (4.3) on `ℝ²/Bℤ²`.** The mode covariance in physical momentum is
`|det B|/Z · χ(2^{-N}q_k) / D^{phys}_ω(Mq_k)`. -/
theorem referenceLatticeTwoEdge_modeCovariance_eq_physical (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (i : ReferenceLatticeTorusFieldMode χ B hB N) :
    referenceLatticeGMT20WardModeCovariance P χ B hB N i =
      ((referenceLatticeVolume B / P.wavefunction.val : ℝ) : ℂ) *
        (referenceLatticeCutoffMultiplier χ B N i.2.val : ℂ) /
        referenceTwoEdgePhysicalDispersion P i.1
          (P.momentumChart (referenceLatticeModeMomentum B i.2.val)) := by
  rw [referenceTwoEdgePhysicalDispersion, P.momentumChart.symm_apply_apply]
  change ((referenceLatticeVolume B / (P.wavefunction.val * Real.sqrt P.discriminant.val) : ℝ) :
      ℂ) * ((referenceLatticeCutoffMultiplier χ B N i.2.val : ℂ) /
        referenceDensityDiracDispersion i.1 (referenceLatticeTorusMomentum B i.2.val)) = _
  rw [referenceLatticeTorusMomentum_eq_physicalModeMomentum]
  push_cast
  ring

/-! ### The two-edge cutoff limit along dilations of a shape -/

/-- GMT20 (4.16) along the dilations `L • B₀` of a fixed shape `B₀`: the ultraviolet limit at
fixed volume, then `L → ∞`. -/
def ReferenceLatticeTwoEdgeCutoffLimit (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (mass chirality otherChirality : Bool) (x : ℝ × ℝ) (S : ℂ) : Prop :=
  ∃ U : Set.Ici (1 : ℝ) → ℂ,
    (∀ᶠ L : Set.Ici (1 : ℝ) in atTop, ∃ hB : ((L : ℝ) • B₀).det ≠ 0,
      (∀ᶠ N in atTop, referenceLatticeGMT20WardInsertion P χ ((L : ℝ) • B₀) hB N 1 ≠ 0) ∧
      Tendsto (fun N => referenceLatticeTwoEdgeCovariance P χ ((L : ℝ) • B₀) hB N mass chirality
        otherChirality x) atTop (𝓝 (U L))) ∧ Tendsto U atTop (𝓝 S)

theorem referenceLatticeTwoEdgeCutoffLimit_unique {P : GMT20WardTorusParameters}
    {χ : ReferenceLatticeProfile} {B₀ : Matrix (Fin 2) (Fin 2) ℝ}
    {mass chirality otherChirality : Bool} {x : ℝ × ℝ} {S T : ℂ}
    (hS : ReferenceLatticeTwoEdgeCutoffLimit P χ B₀ mass chirality otherChirality x S)
    (hT : ReferenceLatticeTwoEdgeCutoffLimit P χ B₀ mass chirality otherChirality x T) :
    S = T := by
  obtain ⟨U, hU, hUlim⟩ := hS
  obtain ⟨V, hV, hVlim⟩ := hT
  have heq : U =ᶠ[atTop] V := by
    filter_upwards [hU, hV] with L hUL hVL
    obtain ⟨_, _, hUL⟩ := hUL
    obtain ⟨_, _, hVL⟩ := hVL
    exact tendsto_nhds_unique hUL hVL
  exact tendsto_nhds_unique (hUlim.congr' heq) hVlim

/-! ### The square model is the instance `B = L • 1` -/

theorem referenceLatticePeriodicMomentum_smul_one_eq_square {L : ℝ} (hL : L ≠ 0) :
    referenceLatticePeriodicMomentum (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      referenceLatticeSquarePeriodicMomentum L := by
  funext p
  rw [referenceLatticePeriodicMomentum_smul_one_eq hL]
  rfl

theorem referenceLatticeGMT20WardModeCovariance_smul_one_eq (P : GMT20WardTorusParameters)
    {L : ℝ} (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    HEq (referenceLatticeGMT20WardModeCovariance P referenceLatticeHoneycombProfile (L • 1) hB N)
      (gmt20WardModeCovariance P L hL N) := by
  unfold referenceLatticeGMT20WardModeCovariance
  rw [referenceLatticeVolume_smul_one_eq]
  exact congr_arg_heq (fun D => referenceLatticeCarrierGMT20WardModeCovariance P D (L ^ 2))
    (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeGMT20WardGaussianKernel_smul_one_eq (P : GMT20WardTorusParameters)
    {L : ℝ} (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    HEq (referenceLatticeGMT20WardGaussianKernel P referenceLatticeHoneycombProfile (L • 1) hB N)
      (gmt20WardGaussianKernel P L hL N) :=
  referenceLatticeCarrierGMT20WardGaussianKernel_congr P (referenceLatticeDatum_smul_one_eq hL hB N)
    (referenceLatticeVolume_smul_one_eq L)

theorem referenceLatticeGMT20WardField_smul_one_eq (P : GMT20WardTorusParameters)
    {L : ℝ} (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (plus chirality : Bool) (x : ℝ × ℝ) :
    HEq (referenceLatticeGMT20WardField P referenceLatticeHoneycombProfile (L • 1) hB N plus
        chirality x)
      (gmt20WardField P L hL N plus chirality x) :=
  referenceLatticeCarrierGMT20WardField_congr P (referenceLatticeDatum_smul_one_eq hL hB N)
    (funext fun k => referenceLatticeModeMomentum_smul_one_eq hL.ne' k) plus chirality x

theorem referenceLatticeGMT20WardInteraction_smul_one_eq (P : GMT20WardTorusParameters)
    {L : ℝ} (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    HEq (referenceLatticeGMT20WardInteraction P referenceLatticeHoneycombProfile (L • 1) hB N)
      (gmt20WardInteraction P L hL N) :=
  referenceLatticeCarrierGMT20WardInteraction_congr P (referenceLatticeDatum_smul_one_eq hL hB N)
    (referenceLatticePeriodicMomentum_smul_one_eq_square hL.ne')

theorem referenceLatticeGMT20WardInsertion_one_smul_one_eq (P : GMT20WardTorusParameters)
    {L : ℝ} (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    referenceLatticeGMT20WardInsertion P referenceLatticeHoneycombProfile (L • 1) hB N 1 =
      gmt20WardInsertion P L hL N 1 :=
  referenceLatticeCarrierGMT20WardInsertion_one_congr P (referenceLatticeDatum_smul_one_eq hL hB N)
    (referenceLatticePeriodicMomentum_smul_one_eq_square hL.ne')
    (referenceLatticeVolume_smul_one_eq L) (referenceLatticeVolume_pos _ hB).ne'
    (pow_ne_zero 2 hL.ne')

theorem referenceLatticeTwoEdgeCovariance_smul_one_eq (P : GMT20WardTorusParameters)
    {L : ℝ} (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (mass chirality otherChirality : Bool) (x : ℝ × ℝ) :
    referenceLatticeTwoEdgeCovariance P referenceLatticeHoneycombProfile (L • 1) hB N mass
        chirality otherChirality x =
      referenceTwoEdgeCovariance P L hL N mass chirality otherChirality x :=
  referenceLatticeCarrierTwoEdgeCovariance_congr P (referenceLatticeDatum_smul_one_eq hL hB N)
    (funext fun k => referenceLatticeModeMomentum_smul_one_eq hL.ne' k)
    (referenceLatticePeriodicMomentum_smul_one_eq_square hL.ne')
    (referenceLatticeVolume_smul_one_eq L) (referenceLatticeVolume_pos _ hB).ne'
    (pow_ne_zero 2 hL.ne') mass chirality otherChirality x

/-- **The square two-edge cutoff limit is the instance `B₀ = 1`** (honeycomb profile). -/
theorem referenceLatticeTwoEdgeCutoffLimit_one_iff (P : GMT20WardTorusParameters)
    (mass chirality otherChirality : Bool) (x : ℝ × ℝ) (S : ℂ) :
    ReferenceLatticeTwoEdgeCutoffLimit P referenceLatticeHoneycombProfile 1 mass chirality
        otherChirality x S ↔
      ReferenceTwoEdgeCutoffLimit P mass chirality otherChirality x S := by
  constructor
  · rintro ⟨U, hU, hlim⟩
    refine ⟨U, ?_, hlim⟩
    filter_upwards [hU] with L hLU
    obtain ⟨hB, h1, h2⟩ := hLU
    have hL : 0 < (L : ℝ) := lt_of_lt_of_le one_pos (Set.mem_Ici.mp L.2)
    refine ⟨hL, ?_, ?_⟩
    · filter_upwards [h1] with N hN
      rwa [← referenceLatticeGMT20WardInsertion_one_smul_one_eq P hL hB N]
    · refine h2.congr fun N => ?_
      exact referenceLatticeTwoEdgeCovariance_smul_one_eq P hL hB N _ _ _ x
  · rintro ⟨U, hU, hlim⟩
    refine ⟨U, ?_, hlim⟩
    filter_upwards [hU] with L hLU
    obtain ⟨hL, h1, h2⟩ := hLU
    have hB := referenceLattice_smul_one_det_ne_zero (L := (L : ℝ)) hL.ne'
    refine ⟨hB, ?_, ?_⟩
    · filter_upwards [h1] with N hN
      rwa [referenceLatticeGMT20WardInsertion_one_smul_one_eq P hL hB N]
    · refine h2.congr fun N => ?_
      exact (referenceLatticeTwoEdgeCovariance_smul_one_eq P hL hB N _ _ _ x).symm

/-! ### The Ward kernel is the reference kernel up to `Z√Δ` -/

/-- On a carrier whose area is the real number `vol`, the Ward covariance is the full reference
covariance divided by `Z√Δ`. (Carrier helper; the premise `D.volume = vol` is discharged by `rfl`
on the lattice, `referenceLatticeGMT20WardGaussianKernel_inv`.) -/
theorem referenceLatticeCarrierGMT20WardGaussianKernel_inv_of_volume
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum) {vol : ℝ}
    (hvol : vol ≠ 0) (hv : D.volume = (vol : ℂ)) :
    (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)⁻¹ =
      (((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹) •
        (referenceLatticeCarrierFullKernel D)⁻¹ := by
  have hc (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :=
    referenceLatticeCarrierGMT20WardModeCovariance_ne_zero P D hvol
      (referenceLatticeCarrierDecode D i)
  have hward : (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)⁻¹ =
      Matrix.diagonal (fun i => referenceLatticeCarrierGMT20WardModeCovariance P D vol
        (referenceLatticeCarrierDecode D i)) := by
    apply Matrix.inv_eq_left_inv
    rw [referenceLatticeCarrierGMT20WardGaussianKernel, Matrix.diagonal_mul_diagonal]
    rw [show (fun i => referenceLatticeCarrierGMT20WardModeCovariance P D vol
        (referenceLatticeCarrierDecode D i) * (referenceLatticeCarrierGMT20WardModeCovariance P D
          vol (referenceLatticeCarrierDecode D i))⁻¹) = fun _ => 1 from
        funext fun i => mul_inv_cancel₀ (hc i)]
    exact Matrix.diagonal_one
  have href : (referenceLatticeCarrierFullKernel D)⁻¹ =
      referenceLatticeCarrierFullCovariance D := by
    rw [← Matrix.transpose_transpose ((referenceLatticeCarrierFullKernel D)⁻¹),
      referenceLatticeCarrierFullKernel_inv_transpose, referenceLatticeCarrierFullCovariance,
      Matrix.diagonal_transpose]
  rw [hward, href, referenceLatticeCarrierFullCovariance, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp only [referenceLatticeCarrierGMT20WardModeCovariance, Pi.smul_apply, smul_eq_mul, hv]
  have hZ := P.wavefunction.property.ne'
  have hΔ := (Real.sqrt_pos.mpr P.discriminant.property).ne'
  push_cast
  field_simp

/-- **The Ward covariance on `ℝ²/Bℤ²` is the reference covariance divided by `Z√Δ`.** -/
theorem referenceLatticeGMT20WardGaussianKernel_inv (P : GMT20WardTorusParameters)
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) :
    (referenceLatticeGMT20WardGaussianKernel P χ B hB N)⁻¹ =
      (((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹) •
        (referenceLatticeTorusFullKernel χ B hB N)⁻¹ :=
  referenceLatticeCarrierGMT20WardGaussianKernel_inv_of_volume P (referenceLatticeDatum χ B hB N)
    (referenceLatticeVolume_pos B hB).ne' rfl

end TiltedIsing.Impl.RG
