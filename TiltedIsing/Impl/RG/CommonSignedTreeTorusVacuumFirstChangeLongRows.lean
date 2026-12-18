-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeLongCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeDifferenceGram
import Mathlib.Tactic

/-! # Uniform plain Gram bound on the named lifted vacuum rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix Lozenge Transfer Weak51
open scoped InnerProductSpace ComplexConjugate

/-- Absorbing the kinetic jet leaves the exact quotient covariance
with a Gram cost equal to its normalized spectral mass. -/
theorem physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (Fchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0) (j : Fin 2) (B : ℝ) (hB : 0 ≤ B) :
    let Γ := torusFirstStepModePeriodLattice T
    let H := EuclideanSpace ℂ (AddChar (HexCoord ⧸ Γ) ℂ)
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let k := torusFirstStepActualModeMomentum G.twist
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    (N : ℝ)⁻¹ * (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, ‖m (k χ)‖) ≤ B →
    ∃ U V : Fin N → H,
      (∀ a b, C a b = ⟪U a,V b⟫_ℂ) ∧
      (∀ a, ‖U a‖ ≤ Real.sqrt B) ∧ ∀ b, ‖V b‖ ≤ Real.sqrt B := by
  classical
  intro Γ H N m k C hmass
  let Q := HexCoord ⧸ Γ
  let x (i : Fin N) := torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i)
  let φ := torusFirstStepModeGauge G.twist
  let f (χ : AddChar Q ℂ) := m (k χ)
  let a (i : Fin N) (χ : AddChar Q ℂ) := φ * χ (-x i)
  let b (i : Fin N) (χ : AddChar Q ℂ) := χ (x i)
  have hφ : ‖φ‖ = 1 := by
    unfold φ torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using (Complex.norm_exp_I_mul_ofReal (-(G.twist 2).arg))
  have ha (i : Fin N) (χ : AddChar Q ℂ) : ‖a i χ‖ ≤ 1 := by
    simp only [a, norm_mul, hφ, χ.norm_apply, mul_one, le_rfl]
  have hb (i : Fin N) (χ : AddChar Q ℂ) : ‖b i χ‖ ≤ 1 := (χ.norm_apply _).le
  obtain ⟨U,V,hUV,hU,hV⟩ := finiteSpectral_gram_of_mass (N : ℝ)⁻¹ B
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hB f a b (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i χ _ => ha i χ) (fun i χ _ => hb i χ) hmass
  refine ⟨U,V,?_,fun i => by simpa using hU i,fun i => by simpa using hV i⟩
  intro i j'
  have hval : C i j' = φ * (N : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, f χ * χ (-(x i-x j')) := by
    have h := physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S O w d hd hangle
      Fchart hscale hO hinside cut hcut hsep r hr j i j'
    simpa only [C, φ, N, m, k, x, f, map_sub] using h
  rw [hval, ← hUV, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_comm φ ((N : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  rw [neg_sub, show x j' - x i = -x i + x j' by abel, AddChar.map_add_eq_mul]
  simp only [a, b]
  ring

/-- The original Berezin site phases preserve the lift's planar Gram
cost. The bound uses the lattice mass before any root or lifted
endpoint is selected. -/
theorem physicalVacuumFirstChange_principalGram_of_latticeMass
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) {q : ℕ} (x z : Fin q → HexCoord)
    {M : ℝ} :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let R := torusFirstStepModeCoordinates
    let I := ↥(Finset.univ.image (R ∘ x))
    let J := ↥(Finset.univ.image (R ∘ z))
    Summable (fun t => ‖f t‖) → (∑' t, ‖f t‖) ≤ M →
    ∃ U W : Fin q → EuclideanSpace ℂ (I × J),
      (∀ a k, physicalVacuumNativeSiteImage S O j (x a) (z k) 0 = ⟪U a,W k⟫_ℂ) ∧
      (∀ a, ‖U a‖ ≤ Real.sqrt M) ∧ ∀ k, ‖W k‖ ≤ Real.sqrt M := by
  intro f R I J hf hM
  obtain ⟨U,W,hUW,hU,hW⟩ := vacuumFirstChange_planarGram_of_latticeMass
    (R ∘ x) (R ∘ z) f hf hM
  let p := torusFirstTreesWhiteSiteGauge y
  let v := torusFirstTreesBlackSiteGauge y
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using (Complex.norm_exp_I_mul_ofReal (-(y 2).arg))
  have hp (x : HexCoord) : ‖p x‖ = 1 := by
    simp [p,torusFirstTreesWhiteSiteGauge,torusFirstStepOrientationCharacter_norm]
  have hv (x : HexCoord) : ‖v x‖ = 1 := by
    simp [v,torusFirstTreesBlackSiteGauge,torusFirstStepOrientationCharacter_norm,hg]
  refine ⟨fun a => conj (p (x a)) • U a, fun k => v (z k) • W k, ?_, ?_, ?_⟩
  · intro a k
    rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply, ← hUW]
    simp only [physicalVacuumNativeSiteImage, AddSubgroup.coe_zero, AddChar.map_zero_eq_one,
      one_mul, add_zero, Function.comp_apply, f, R, p, v]
    ring
  · intro a
    simpa only [norm_smul, Complex.norm_conj, hp, one_mul] using hU a
  · intro k
    simpa only [norm_smul, hv, one_mul] using hW k

end TiltedIsing.Impl.RG.Packet3

