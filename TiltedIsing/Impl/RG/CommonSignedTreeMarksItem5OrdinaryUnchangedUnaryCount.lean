-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChildSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryEstimate
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryScaling
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryExteriorMass
import Mathlib.Tactic

/-! # Canonical unary counting on the unchanged ordinary cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The original finite center and component sum at one canonical self contraction. -/
@[expose] noncomputable def ordinaryUnchangedUnaryColorRow {D : KernelChart} (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (d : JetKernelOneStepCanonicalSelfIndex) (l : Fin d.datum.external → JetLeg)
    (x : Fin d.datum.external → Pt) : ENNReal :=
  let a := d.datum
  let H : Hist j := fun i => X.history i.val
  ∑ v ∈ Item5CenteredUnmarkedAddress.window (d := a.family) (e := [])
    ((F.1.lattice j).internalAt x a.pairs) (Item5CenteredState.selection D j),
    (v.addressChildren (D := D) H (X.source j) a.mask (X.paired j).value l x
      (X.addressRemainder j)).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)

/-- Remove the exterior average without changing the original unary cutoff. -/
theorem ordinaryUnchangedWickMassAtArity_zero_le_colors {D : KernelChart} (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    X.ordinaryUnchangedWickMassAtArity F j 0 κ b τ keep ≤
      Item5OrdinaryRow.mass (fun r =>
        ∑ d ∈ (F.1.lattice j).self (r.1 + 1),
          X.ordinaryUnchangedUnaryColorRow F j τ keep d.val
            (r.2.1 ∘ Fin.cast d.property) (r.2.2.val ∘ Fin.cast d.property)) κ b s t := by
  intro s t
  unfold ordinaryUnchangedWickMassAtArity
  refine le_trans ?_ (Item5OrdinaryRow.mass_exteriorProbes_le D _ κ b s t)
  apply Item5OrdinaryRow.mass_mono
  intro r
  apply Finset.sum_le_sum
  intro π _
  apply mul_le_mul_right
  rw [Finset.sum_filter]
  simp only [Item5UnmarkedFieldAddress.window, Finset.sum_sigma, Finset.sum_disjSum]
  simp [Item5FieldColor.siblings, Item5FieldColor.datum, ordinaryUnchangedUnaryColorRow,
    Item5OrdinaryRow.slot, Item5RemainderSlot.exteriorProbe, jetRelativePermute,
    Function.comp_def]
  exact le_rfl

/-- The canonical unary color count applied to the original one-sided
ordinary rows. The input of this comparison is the fixed-datum pinned
position estimate, with all child selectors at the original cutoff. -/
theorem ordinaryUnchangedWickMassAtArity_zero_le_of_pinnedMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    {κ b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 < cΓ) (τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    (ζ : ℂ) (hz : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    (R : Item5OrdinaryRow → ENNReal) :
    let s := infraredScale D.shell j
    (∀ (d : JetKernelOneStepCanonicalSelfIndex) (pin : Fin d.datum.external),
      (∑' l : Fin d.datum.external → JetLeg,
        ∑' x : {x : Fin d.datum.external → Pt // x pin = 0},
          ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
            X.ordinaryUnchangedUnaryColorRow F j τ keep d l x.val) ≤
        ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
          (‖ζ‖ * cΓ * s) ^ d.datum.pairs * ‖ζ⁻¹ ^ ((d.1 + 2) / 2)‖) *
            ∑' l : Fin (d.1 + 2) → JetLeg, if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
              Item5OrdinaryRow.slice R κ s (n := d.1 + 1) l else 0) →
    X.ordinaryUnchangedWickMassAtArity F j 0 κ b τ keep ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        Item5OrdinaryRow.mass R κ b s s := by
  intro s hPretrim
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let α := 1 / Real.sqrt (2 * ‖ζ‖)
  let lam := Real.sqrt cΓ / b
  let Q := X.ordinaryUnchangedUnaryColorRow F j τ keep
  have hscalar : 4 * jetKernelOneStepSelfConstant * lam ^ 2 =
      4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2 := by
    dsimp only [lam]
    rw [div_pow, Real.sq_sqrt hΓ.le]
    ring
  rw [← hscalar]
  apply (X.ordinaryUnchangedWickMassAtArity_zero_le_colors F j κ b τ keep).trans
  rw [infraredScale_succ]
  let J (d : JetKernelOneStepCanonicalSelfIndex) :=
    ENNReal.ofReal (4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)) *
      (ENNReal.ofReal (b ^ (d.1 + 2) * s ^ (((d.1 + 2 : ℕ) : ℝ) / 2 - 2)) *
        ((d.1 + 2).factorial : ENNReal)⁻¹) *
      (∑' l : Fin (d.1 + 2) → JetLeg,
        if d.datum.mask 0 (fun i => l (Fin.cast (d.datum.length 0) i)) then
          Item5OrdinaryRow.slice R κ s (n := d.1 + 1) l else 0)
  refine le_trans ?_ (Item5OrdinaryRow.tsum_unary_colorSlice_le R κ b s α lam
    (by dsimp [α]; positivity) (by dsimp [lam]; positivity) hreserve)
  let B := fun n : ℕ => {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = n + 1}
  let U (n : ℕ) (d : B n) (z : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) :=
    Item5OrdinaryRow.weight ⟨n, z⟩ κ b s (s / 2) *
      Q d.val (z.1 ∘ Fin.cast d.property) (z.2.val ∘ Fin.cast d.property)
  have hpoint (n : ℕ) (d : B n) : (∑' z, U n d z) ≤ J d.val := by
    obtain ⟨d, hd⟩ := d
    let pin : Fin d.datum.external := Fin.cast hd.symm 0
    let e : ((Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) ≃
        ((Fin d.datum.external → JetLeg) × {x : Fin d.datum.external → Pt // x pin = 0}) :=
      (Equiv.arrowCongr (Fin.castOrderIso hd.symm).toEquiv (Equiv.refl JetLeg)).prodCongr
        ((Equiv.arrowCongr (Fin.castOrderIso hd.symm).toEquiv (Equiv.refl Pt)).subtypeEquiv
          (fun x => by
            change x 0 = 0 ↔ x (Fin.cast hd (Fin.cast hd.symm 0)) = 0
            rw [Fin.cast_cast, Fin.cast_eq_self]))
    let C : ENNReal :=
      ENNReal.ofReal (b ^ d.datum.external *
        (s / 2) ^ ((d.datum.external : ℝ) / 2 - 2)) * (d.datum.external.factorial : ENNReal)⁻¹
    let K (z : (Fin d.datum.external → JetLeg) × {x : Fin d.datum.external → Pt // x pin = 0}) :=
      ENNReal.ofReal ((s / 2) ^ jetWordOrder z.1 *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s z.2.val))) * Q d z.1 z.2.val
    have hU (z : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) :
        U n ⟨d, hd⟩ z = C * K (e z) := by
      have hL : wickSpatialSites s (z.2.val ∘ Fin.cast hd) = wickSpatialSites s z.2.val := by
        unfold wickSpatialSites
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨Fin.cast hd i, hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨Fin.cast hd.symm i, by rwa [Fin.cast_cast, Fin.cast_eq_self]⟩
      have hJ : jetWordOrder (z.1 ∘ Fin.cast hd) = jetWordOrder z.1 :=
        (Fin.castOrderIso hd).toEquiv.sum_comp (fun i => (z.1 i).2.order)
      change _ = C * (ENNReal.ofReal ((s / 2) ^ jetWordOrder (z.1 ∘ Fin.cast hd) *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (z.2.val ∘ Fin.cast hd)))) * _)
      have hC : C = ENNReal.ofReal (b ^ (n + 1) *
          (s / 2) ^ (((n + 1 : ℕ) : ℝ) / 2 - 2)) * ((n + 1).factorial : ENNReal)⁻¹ :=
        congrArg (fun k : ℕ => ENNReal.ofReal (b ^ k * (s / 2) ^ ((k : ℝ) / 2 - 2)) *
          (k.factorial : ENNReal)⁻¹) hd
      dsimp only [U, Item5OrdinaryRow.weight]
      rw [hL, hJ, hC, mul_assoc]
      rfl
    simp_rw [hU]
    rw [ENNReal.tsum_mul_left, e.tsum_eq, ENNReal.tsum_prod']
    apply (mul_le_mul_right (hPretrim d pin) C).trans_eq
    rw [← mul_assoc]
    congr 1
    let wOut := b ^ d.datum.external * (s / 2) ^ ((d.datum.external : ℝ) / 2 - 2)
    let wIn := b ^ (d.1 + 2) * s ^ (((d.1 + 2 : ℕ) : ℝ) / 2 - 2)
    let dOut := (d.datum.external.factorial : ℝ)
    let dIn := ((d.1 + 2).factorial : ℝ)
    let G := ‖jetKernelOneStepDatumNormalization d.datum.family‖ *
      (‖ζ‖ * cΓ * s) ^ d.datum.pairs * ‖ζ⁻¹ ^ ((d.1 + 2) / 2)‖
    let L := 4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)
    have hOut : 0 < dOut := by dsimp [dOut]; exact_mod_cast Nat.factorial_pos _
    have hIn : 0 < dIn := by dsimp [dIn]; exact_mod_cast Nat.factorial_pos _
    have hL : 0 ≤ L := by dsimp [L, α, lam]; positivity
    have hw : 0 ≤ wOut := by dsimp [wOut]; positivity [hs]
    change (ENNReal.ofReal wOut * (d.datum.external.factorial : ENNReal)⁻¹) * ENNReal.ofReal G =
      ENNReal.ofReal L * (ENNReal.ofReal wIn * ((d.1 + 2).factorial : ENNReal)⁻¹)
    have hc₁ : ENNReal.ofReal (wOut / dOut) =
        ENNReal.ofReal wOut * (d.datum.external.factorial : ENNReal)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hOut]
      simp only [dOut, ENNReal.ofReal_natCast, div_eq_mul_inv]
    have hc₂ : ENNReal.ofReal (wIn / dIn) =
        ENNReal.ofReal wIn * ((d.1 + 2).factorial : ENNReal)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hIn]
      simp only [dIn, ENNReal.ofReal_natCast, div_eq_mul_inv]
    rw [← hc₁, ← hc₂, ← ENNReal.ofReal_mul (div_nonneg hw hOut.le), ← ENNReal.ofReal_mul hL]
    exact congrArg ENNReal.ofReal (item5_unary_datum_engineering d ζ hz hb hs hΓ)
  have hInject : Function.Injective (fun u : Σ n : ℕ, B n => u.2.val) := by
    rintro ⟨n, d⟩ ⟨k, e⟩ he
    have hn : n = k := Nat.succ.inj (d.property.symm.trans ((congrArg (fun t => t.datum.external) he).trans e.property))
    subst k
    exact congrArg (Sigma.mk n) (Subtype.ext he)
  calc
    _ ≤ ∑' n, ∑' d : B n, ∑' z, U n d z := by
      unfold Item5OrdinaryRow.mass
      rw [ENNReal.tsum_sigma']
      apply ENNReal.tsum_le_tsum
      intro n
      have hs (z : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) :
          (if (⟨n, z⟩ : Item5OrdinaryRow).1 = 0 then 0 else
            Item5OrdinaryRow.weight ⟨n, z⟩ κ b s (s / 2) *
              ∑ d ∈ (F.1.lattice j).self (n + 1),
                Q d.val (z.1 ∘ Fin.cast d.property) (z.2.val ∘ Fin.cast d.property)) ≤
              ∑' d : B n, U n d z := by
        split
        · exact bot_le
        · rw [Finset.mul_sum]
          exact ENNReal.sum_le_tsum _
      exact (ENNReal.tsum_le_tsum hs).trans_eq ENNReal.tsum_comm
    _ ≤ ∑' n, ∑' d : B n, J d.val :=
      ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (hpoint n))
    _ ≤ ∑' d, J d := by
      exact (ENNReal.tsum_sigma' (f := fun u : Σ n, B n => J u.2.val)).symm.le.trans
        (ENNReal.tsum_comp_le_tsum_of_injective hInject J)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
