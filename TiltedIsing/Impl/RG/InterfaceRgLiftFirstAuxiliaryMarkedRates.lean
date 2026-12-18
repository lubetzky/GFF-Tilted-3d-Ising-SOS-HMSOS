-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedEnvelope
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRawEnvelope
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliarySectorGas
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryEnvelope
import TiltedIsing.Impl.Interface.InterfaceMarkedGasNumeric
import TiltedIsing.Impl.Lozenge.GeometryMixedThinNumerics

/-! # The exact thin and fat marked sums of the revised coefficient -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S" => U.sectorEquiv s
local notation "Contact" => U.family.Plaquette (some s)
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S)

/-- The exact high-cost mass used for the thin/fat split, counting the raw
size of every high-cost marked base group in a final overlap group. -/
def auxiliaryLiftFirstHighCostMass (t β : ℝ)
    (F : Finset (auxiliaryLiftFirstNormalizedGasData U s t).Config) : ℝ :=
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let size (g : G.Config) := ((G.pattern g).card : ℝ)
  ∑ g ∈ F.filter (fun g => size g ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g),
    size g

private theorem liftFirstCost_nonneg (hS : AuxiliarySectorVerticalActive S)
    (g : (auxiliaryLiftFirstNormalizedGasData U s 0).Config) :
    0 ≤ auxiliaryLiftFirstGasCost U s g := by
  unfold auxiliaryLiftFirstGasCost
  apply Finset.sum_nonneg
  intro o _
  apply mul_nonneg (Nat.cast_nonneg _)
  rcases o with B | ⟨m, a⟩
  · exact auxiliaryHistory_excess_nonneg U s hS B.val
  · rcases m with m | x <;> exact Nat.cast_nonneg _

private theorem liftFirstHighCostMass_le (hS : AuxiliarySectorVerticalActive S)
    (t β : ℝ) (F : Finset (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    auxiliaryLiftFirstHighCostMass U s t β F ≤
      interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s (familyConfig F) := by
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let B := interfaceHistoryBudget β
  let size (g : G.Config) := ((G.pattern g).card : ℝ)
  let H := F.filter (fun g => size g ≤ B * auxiliaryLiftFirstGasCost U s g)
  have hadd : (∑ g ∈ F, auxiliaryLiftFirstGasCost U s g) =
      auxiliaryLiftFirstGasCost U s (familyConfig F) := by
    change (∑ g ∈ F, g.sum (fun o l => (l : ℝ) * auxiliaryLiftFirstGasObjectCost U s o)) =
      (∑ g ∈ F, g).sum (fun o l => (l : ℝ) * auxiliaryLiftFirstGasObjectCost U s o)
    apply Finsupp.sum_finsetSum_index
    · intro o
      simp
    · intro o a b
      rw [Nat.cast_add, add_mul]
  calc
    _ = ∑ g ∈ H, size g := rfl
    _ ≤ ∑ g ∈ H, B * auxiliaryLiftFirstGasCost U s g :=
      Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2
    _ ≤ ∑ g ∈ F, B * auxiliaryLiftFirstGasCost U s g :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ =>
        mul_nonneg (interfaceHistoryBudget_nonneg β) (liftFirstCost_nonneg U s hS g)
    _ = _ := by rw [← Finset.mul_sum, hadd]

/-- Thin and fat absolute envelopes use the same exact final overlap-group
fiber. The thin test uses the total high-cost mass in that fiber. -/
def auxiliaryLiftFirstEnlargedSplitEnvelope (thin : Bool) (t β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact) : ℝ≥0∞ :=
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val
  ∑' B : SummandFiber base window P,
    let mass := auxiliaryLiftFirstHighCostMass U s t β (B.val.map (Function.Embedding.subtype _))
    if decide (β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) ≤ mass) = thin then
      ENNReal.ofReal |∏ g ∈ B.val, G.weight g.val| else 0

/-- The fat envelope is dominated by the unsplit marked sum with exactly
the same enlarged group index. -/
theorem auxiliaryLiftFirstEnlargedSplitEnvelope_le_total (thin : Bool) (t β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact) :
    auxiliaryLiftFirstEnlargedSplitEnvelope U s thin t β L hL R hR P ≤
      auxiliaryLiftFirstEnlargedAbsoluteEnvelope U s t β L hL R hR P := by
  unfold auxiliaryLiftFirstEnlargedSplitEnvelope auxiliaryLiftFirstEnlargedAbsoluteEnvelope
  apply ENNReal.tsum_le_tsum
  intro B
  dsimp only
  split <;> first | exact le_rfl | exact bot_le

/-- The exact thin terms are bounded by the full window gas at half
temperature, times the source's extracted Boltzmann factor. -/
theorem auxiliaryLiftFirstEnlargedThinEnvelope_le_halfWindow
    (hS : AuxiliarySectorVerticalActive S) (β : ℝ) (hβ : 0 < β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact) :
    let H := auxiliaryLiftFirstNormalizedGasData U s (β / 2)
    auxiliaryLiftFirstEnlargedSplitEnvelope U s true β β L hL R hR P ≤
      ENNReal.ofReal (Real.exp (-(β / 2) * β ^ (-(1 / 10 : ℝ)) /
        interfaceHistoryBudget β * (P.card : ℝ))) *
      (∑' g : H.Config, if H.pattern g ⊆ P then H.absWeight g else 0) := by
  intro H
  let G := auxiliaryLiftFirstNormalizedGasData U s β
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => auxiliaryLiftFirstEnlargedWindow U s β β L hL R hR g.val
  let e := (auxiliaryLiftFirstBaseFamilyEquiv U s hS β).symm.trans
    (markedGasFamilyEquiv G.ov G.ov_symm)
  let image (B : SummandFiber base window P) : G.Config := e ⟨B.val, B.2.1.2.1⟩
  have hinj : Function.Injective image := by
    intro B D he
    have h := congrArg (fun b : {B : Finset Atom // Compatible base B} => b.val) (e.injective he)
    exact Subtype.ext h
  let a := ENNReal.ofReal (Real.exp (-(β / 2) * β ^ (-(1 / 10 : ℝ)) /
    interfaceHistoryBudget β * (P.card : ℝ)))
  let w (g : G.Config) := if H.pattern g ⊆ P then H.absWeight g else 0
  change _ ≤ a * ∑' g, w g
  rw [← ENNReal.tsum_mul_left]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hinj (fun g => a * w g))
  unfold auxiliaryLiftFirstEnlargedSplitEnvelope
  apply ENNReal.tsum_le_tsum
  intro B
  dsimp only
  split
  · rename_i hB
    let F := (auxiliaryLiftFirstBaseFamilyEquiv U s hS β).symm ⟨B.val, B.2.1.2.1⟩
    have he : image B = familyConfig F.val := rfl
    have hpat : G.pattern (image B) ⊆ P := by
      rw [he]
      intro p hp
      obtain ⟨o, ho, hp⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨g, hg, hog⟩ := exists_member_of_mem_support ho
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hg
      have hraw : p ∈ base b := Finset.mem_biUnion.mpr ⟨o, hog, hp⟩
      have hwin : p ∈ window b :=
        (auxiliaryLiftFirstGas_exists_enlargedWindow U s β β b.val L hL R hR).choose_spec.1 hraw
      rw [← B.2.2]
      exact Finset.mem_biUnion.mpr ⟨b, hb, hwin⟩
    have hH : H.pattern (image B) = G.pattern (image B) :=
      congrArg (fun f => (image B).support.biUnion f) (auxiliaryLiftFirstGas_foot_eq U s (β / 2) β)
    have hsize : β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) ≤
        auxiliaryLiftFirstHighCostMass U s β β F.val := of_decide_eq_true hB
    have hcost := hsize.trans (liftFirstHighCostMass_le U s hS β β F.val)
    have hd := (div_le_iff₀ (interfaceHistoryBudget_pos hβ)).mpr (hcost.trans_eq (mul_comm _ _))
    have hw : ENNReal.ofReal |∏ g ∈ B.val, G.weight g.val| = G.absWeight (image B) := by
      rw [he, GasData.absWeight,
        familyConfig_prod G.ov G.weight (fun _ _ h => GasData.weight_add h) G.weight_zero F.val F.2]
      change _ = ENNReal.ofReal |∏ g ∈ B.val.map (Function.Embedding.subtype _), G.weight g|
      rw [Finset.prod_map]
      rfl
    rw [hw, auxiliaryLiftFirstGasAbsWeight_shift U s β (β / 2),
      show β - β / 2 = β / 2 by ring, show w (image B) = H.absWeight (image B) from
        ite_eq_left (hH.symm ▸ hpat)]
    gcongr
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [he]
    calc
      _ ≤ -(β / 2) * (β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) / interfaceHistoryBudget β) :=
        mul_le_mul_of_nonpos_left hd (by linarith)
      _ = _ := by ring
  · exact bot_le

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The exact terms of one final overlap block are split at high-cost mass
-- β^(-1/10)|P|. The bounds are on the sums of absolute labelled weights.
-- The rates are uniform in the active auxiliary matching and its periods.
theorem auxiliaryLiftFirstEnlargedSplitEnvelope_rates :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
        (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
        (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
        (P : Finset (U.family.Plaquette (some s))),
        P ⊆ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) →
        auxiliaryLiftFirstEnlargedSplitEnvelope U s true β β L hL R hR P ≤
          ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.card : ℝ))) ∧
        auxiliaryLiftFirstEnlargedSplitEnvelope U s false β β L hL R hR P ≤
          ENNReal.ofReal (Real.exp (η β * (P.card : ℝ))) := by
  obtain ⟨η, hη, hb⟩ := auxiliaryLiftFirstGasWindowAbsSum_vanishingRate U
  obtain ⟨ζ, hζ, hf⟩ := auxiliaryLiftFirstEnlargedAbsoluteEnvelope_vanishingRate U
  have half : Tendsto (fun β : ℝ => β / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hsmall := (hη.comp half).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop 16
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [half.eventually hb, hsmall, hlarge, hf, eventually_ge_atTop (1 : ℝ)]
    with β hb hsmall hlarge hf hβ
  intro s hS L hL R hR P hP
  refine ⟨?_, (auxiliaryLiftFirstEnlargedSplitEnvelope_le_total U s false β β L hL R hR P).trans
      (hf s hS L hL R hR P hP)⟩
  have hpos : 0 < β := zero_lt_one.trans_le hβ
  have hBp : 0 < interfaceHistoryBudget β := interfaceHistoryBudget_pos hpos
  have hB : interfaceHistoryBudget β ≤ 4 * Real.sqrt β := by
    change 2 * Sos.historyBudget β ≤ _
    linarith [historyBudget_le_two_sqrt hβ]
  have hpay := interface_thin_exponent_ge β (interfaceHistoryBudget β) 0 hpos hBp hB
    (Real.sqrt_nonneg β)
  rw [max_eq_left hBp.le] at hpay
  have hscale : -(β / 2) * β ^ (-(1 / 10 : ℝ)) / interfaceHistoryBudget β + η (β / 2) ≤
      -(β ^ (2 / 5 : ℝ) / 16) := by
    change η (β / 2) < 1 at hsmall
    change 16 ≤ β ^ (2 / 5 : ℝ) at hlarge
    rw [neg_mul, neg_div]
    linarith
  refine (auxiliaryLiftFirstEnlargedThinEnvelope_le_halfWindow U s hS β hpos L hL R hR P).trans ?_
  have hbudget := hb s hS P hP
  refine (mul_le_mul' le_rfl hbudget).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)

/-- The two filters partition the absolute weights of the exact coefficient. -/
theorem auxiliaryLiftFirstEnlargedSplitEnvelope_add (t β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact) :
    auxiliaryLiftFirstEnlargedSplitEnvelope U s true t β L hL R hR P +
      auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β L hL R hR P =
        auxiliaryLiftFirstEnlargedAbsoluteEnvelope U s t β L hL R hR P := by
  unfold auxiliaryLiftFirstEnlargedSplitEnvelope auxiliaryLiftFirstEnlargedAbsoluteEnvelope
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro B
  dsimp only
  split <;> simp_all

/-- The revised signed coefficient is bounded by the exact thin and fat
marked envelopes (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstEnlargedContactCoefficient_le_splitEnvelopes :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
      (R : ℝ) (hR : 2 ≤ R) (P : Finset (U.family.Plaquette (some s))),
      ENNReal.ofReal |auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR P| ≤
        auxiliaryLiftFirstEnlargedSplitEnvelope U s true t β L hL R hR P +
          auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β L hL R hR P := by
  obtain ⟨t₀, h₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_sectorGas U
  refine ⟨t₀, ?_⟩
  intro t ht s hS β L hL R hR P
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset (U.family.Plaquette (some s)) := fun g => G.pattern g.val
  let window : Atom → Finset (U.family.Plaquette (some s)) :=
    fun g => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val
  let B := SummandFiber base window P
  let F := {F : Finset G.Config // ValidFamily G.ov F}
  let j (b : B) : F := (auxiliaryLiftFirstBaseFamilyEquiv U s hS t).symm ⟨b.val, b.2.1.2.1⟩
  have hinj : Function.Injective j := by
    intro a b he
    have hv := congrArg (fun f : {F : Finset Atom // Compatible base F} => f.val)
      ((auxiliaryLiftFirstBaseFamilyEquiv U s hS t).symm.injective he)
    exact Subtype.ext hv
  let w (b : B) := ∏ a ∈ b.val, G.weight a.val
  have hw (b : B) : (∏ g ∈ (j b).val, G.weight g) = w b := by
    change (∏ g ∈ b.val.map (Function.Embedding.subtype _), G.weight g) = _
    rw [Finset.prod_map]
    rfl
  have hsum := (h₀ t ht s).1
  unfold auxiliaryLiftFirstSectorGasPresentation at hsum
  rw [ite_eq_left hS] at hsum
  have hs : Summable (fun b => ‖w b‖) :=
    (hsum.comp_injective hinj).congr (fun b => congrArg norm (hw b))
  have ha : Summable (fun b => |w b|) := by simpa only [Real.norm_eq_abs] using hs
  rw [auxiliaryLiftFirstEnlargedSplitEnvelope_add]
  change ENNReal.ofReal |∑' b : B, w b| ≤ ∑' b : B, ENNReal.ofReal |w b|
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => abs_nonneg (w b)) ha]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs)

end
end TiltedIsing.Impl.RG
