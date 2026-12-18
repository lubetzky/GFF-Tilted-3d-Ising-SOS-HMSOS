-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPrimitive
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedPrimitiveMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Counting original unary quartics at their primitive input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

/-- After the Fourier assignments have been collected, the original
UV history at one input keeps its balanced choice, tree and deletion
history, with the constant representative of the Fourier assignments. -/
abbrev NativeUnaryQuarticHistoryAt {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T J) :=
  let P : Fin 1 → TorusFirstTreesInput T J := fun _ => p
  let word := physicalTorusOuterWords P
  let label := firstTreeInputSlotLabel word
  let colour j := (label j).2 != 0
  {h : TorusFirstStepBBFCoordinateIndex (d := 1) (firstTreeInputWordFamily word) colour //
    physicalT3OuterEmittedDegree (⟨P, h⟩ : PhysicalTorusOuterHistory J 1 1) = 4 ∧
      ∀ i, h.2.2.2 i = 0}

/-- The balanced choice determines the native unary quartic after
Fourier collection. The selected tree is empty and its compatible
marking is the unique zero-deletion history. -/
theorem nativeUnaryQuarticHistoryAt_card_le
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J) :
    Fintype.card (NativeUnaryQuarticHistoryAt p) ≤
      (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords (fun _ : Fin 1 => p)))).choose 4 := by
  let word := physicalTorusOuterWords (fun _ : Fin 1 => p)
  let colour j := (firstTreeInputSlotLabel word j).2 != 0
  let e (h : NativeUnaryQuarticHistoryAt p) :
      {s : TorusFirstStepBBFChoice colour //
        firstTreeRoleCount (firstTreeChoiceRole colour s.val) .external = 4} :=
    ⟨h.val.1, h.property.1⟩
  refine (Fintype.card_le_of_injective e ?_).trans (physicalT3_uvFourSlotChoice_card_le colour)
  rintro ⟨⟨c, t, k, u⟩, hu⟩ ⟨⟨c', t', k', u'⟩, hu'⟩ he
  have hc : c = c' := congrArg Subtype.val he
  subst c'
  have htEmpty (s : {S // S ∈ wickSpanningTrees (V := Fin 1)}) : s.val = ∅ :=
    Finset.card_eq_zero.mp (by simpa using wickSpanningTrees_card s.property)
  have ht : t = t' := Subtype.ext ((htEmpty t).trans (htEmpty t').symm)
  subst t'
  have hlen : t.val.toList.length = 0 := by rw [Finset.length_toList, htEmpty t, Finset.card_empty]
  have hk : k = k' := by
    apply Subtype.ext
    let m := firstTreeRoleCount (firstTreeChoiceRole colour c.val) .fastBlack
    change (k.val : ContractionHistory m t.val.toList.length) = k'.val
    let noMarks : Subsingleton (ContractionHistory m t.val.toList.length) := by
      rw [hlen]
      exact inferInstanceAs (Subsingleton Unit)
    exact Subsingleton.elim _ _
  subst k'
  have hU : u = u' := funext fun i => (hu.2 i).trans (hu'.2 i).symm
  subst u'
  rfl

/-- The four choices and the internal tree length together fit into
two endpoint size reserves, both chosen before the scale and the
input. The displayed constant is independent of pattern size. -/
theorem physicalT3_uvQuartic_count_mul_length_le_of_sizeReserve
    (P : TorusFirstTreesPlanarInput) {s sMax c δ : ℝ}
    (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c) (hδ : 0 < δ) :
    (((2 * P.edges.card).choose 4 : ℕ) : ℝ) * Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength P)) ≤
      (384 / δ^4 * Real.exp (c^2 * sMax / (2*δ))) * Real.exp ((2*δ) * (P.edges.card : ℝ)) := by
  let n : ℝ := P.edges.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hchoose : (((2 * P.edges.card).choose 4 : ℕ) : ℝ) ≤ (2*n)^4 := by
    dsimp only [n]
    exact_mod_cast Nat.choose_le_pow (2 * P.edges.card) 4
  have hpoly := Real.pow_div_factorial_le_exp (δ*n) (mul_nonneg hδ.le hn) 4
  norm_num at hpoly
  have hδ₄ : 0 < δ^4 := pow_pos hδ _
  have hdegree : (2*n)^4 ≤ (384 / δ^4) * Real.exp (δ*n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ₄]
    calc
      (2*n)^4 * δ^4 = 384 * ((δ*n)^4 / 24) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by norm_num)
  have hgeom := vacuumInputConnectingLength_exp_le_of_sizeReserve P hs hMax hc hδ
  refine (mul_le_mul (hchoose.trans hdegree) hgeom (Real.exp_nonneg _)
    (mul_nonneg (div_nonneg (by norm_num) hδ₄.le) (Real.exp_nonneg _))).trans_eq ?_
  rw [show 2*δ*n = δ*n + δ*n by ring, Real.exp_add]
  ring

/-- Sum a pinned profile on the original history index by first summing
the reserved activities of histories with the same pinned site. -/
theorem physicalT3_uvRootProfile_le_of_siteActivity
    {H X : Type*} (root : H → X) (activity : H → ℝ≥0∞) (g : X → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ x, (∑' h : {h : H // root h = x}, activity h.val) ≤ B) :
    (∑' h, activity h * g (root h)) ≤ B * ∑' x, g x := by
  let e := Equiv.sigmaFiberEquiv root
  rw [← e.tsum_eq (fun h => activity h * g (root h)), ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc
    _ = ∑' h : {h : H // root h = x}, activity h.val * g x :=
      tsum_congr fun h => by simp [e, h.property]
    _ = _ := ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_right (hB x) bot_le

/-- A site cap for input activities supplies the site cap for their
primitive histories. The pinned slot belongs to the original input's
support. Each input pays its history fibre before the profile is summed. -/
theorem physicalT3_uvRootProfile_le_of_inputActivity
    {H A X : Type*} [DecidableEq X]
    (input : H → A) (root : H → X) (support : A → Finset X)
    (weight : H → ℝ≥0∞) (activity : A → ℝ≥0∞) (g : X → ℝ≥0∞) (B : ℝ≥0∞)
    (hroot : ∀ h, root h ∈ support (input h))
    (hinput : ∀ p, (∑' h : {h : H // input h = p}, weight h.val) ≤ activity p)
    (hsite : ∀ x, (∑' p, if x ∈ support p then activity p else 0) ≤ B) :
    (∑' h, weight h * g (root h)) ≤ B * ∑' x, g x := by
  apply physicalT3_uvRootProfile_le_of_siteActivity root weight g B
  intro x
  let F := {h : H // root h = x}
  let p : F → A := input ∘ Subtype.val
  let e := Equiv.sigmaFiberEquiv p
  rw [← e.tsum_eq (fun h : F => weight h.val), ENNReal.tsum_sigma']
  refine (ENNReal.tsum_le_tsum fun a => ?_).trans (hsite x)
  by_cases ha : x ∈ support a
  · rw [ite_eq_left ha]
    refine le_trans ?_ (hinput a)
    let f : {h : F // p h = a} → {h : H // input h = a} :=
      fun h => ⟨h.val.val, h.property⟩
    have hf : Function.Injective f := fun h k hk =>
      Subtype.ext (Subtype.ext (congrArg (fun y : {h : H // input h = a} => y.val) hk))
    change (∑' h, weight (f h).val) ≤ _
    exact ENNReal.tsum_comp_le_tsum_of_injective hf (fun h => weight h.val)
  · rw [ite_eq_right ha]
    exact le_of_eq (ENNReal.tsum_eq_zero.mpr fun h => (ha (by
      have hs := hroot h.val.val
      rwa [h.val.property, show input h.val.val = a from h.property] at hs)).elim)

/-- The native per-input activity absorbs the finite quartic fibre and
the internal tree reserve. This step uses only the original primitive
histories and therefore has no factor for intermediate Fourier labels. -/
theorem nativeUnaryQuarticHistoryAt_sum_le_of_sizeReserve
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J)
    (P : TorusFirstTreesPlanarInput)
    (hsize : Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords (fun _ : Fin 1 => p))) =
      2 * P.edges.card)
    {s sMax c δ K : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hK : 0 ≤ K)
    (mass : NativeUnaryQuarticHistoryAt p → ℝ≥0∞) (activity : ℝ≥0∞)
    (hm : ∀ h, mass h ≤ ENNReal.ofReal K * activity) :
    (∑' h, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength P))) * mass h) ≤
      ENNReal.ofReal (K * (384 / δ^4 * Real.exp (c^2 * sMax / (2*δ)))) *
        (ENNReal.ofReal (Real.exp ((2*δ) * (P.edges.card : ℝ))) * activity) := by
  let I := NativeUnaryQuarticHistoryAt p
  let a := Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength P))
  let C := 384 / δ^4 * Real.exp (c^2 * sMax / (2*δ))
  let D := Real.exp ((2*δ) * (P.edges.card : ℝ))
  have hcard : Fintype.card I ≤ (2 * P.edges.card).choose 4 := by
    simpa only [hsize] using nativeUnaryQuarticHistoryAt_card_le p
  have hcoef : (Fintype.card I : ℝ) * a ≤ C * D :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_nonneg _)).trans
      (physicalT3_uvQuartic_count_mul_length_le_of_sizeReserve P hs hMax hc hδ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hnat : ENNReal.ofReal (Fintype.card I : ℝ) = Fintype.card I := ENNReal.ofReal_natCast _
  change (∑' h : I, ENNReal.ofReal a * mass h) ≤ _
  calc
    _ ≤ ∑' _ : I, ENNReal.ofReal a * (ENNReal.ofReal K * activity) :=
      ENNReal.tsum_le_tsum fun h => mul_le_mul_of_nonneg_left (hm h) bot_le
    _ = ENNReal.ofReal ((Fintype.card I : ℝ) * a) * (ENNReal.ofReal K * activity) := by
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), hnat, mul_assoc]
    _ ≤ ENNReal.ofReal (C * D) * (ENNReal.ofReal K * activity) :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) bot_le
    _ = _ := by
      change _ = ENNReal.ofReal (K*C) * (ENNReal.ofReal D * activity)
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hK]
      ac_rfl

/-- The torus quartic profile costs one weighted line mass when
summed with the size-reserved input activity. The other three line
masses belong to the fixed-primitive inequality. -/
theorem nativeUnaryQuarticHistoryAt_rootProfile_le_of_inputBudget
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {I : Type}
    (input : I → TorusFirstTreesInput T J) (hinj : Function.Injective input)
    (P : I → TorusFirstTreesPlanarInput) (size : TorusFirstTreesInput T J → ℕ)
    (hsize : ∀ p, Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords (fun _ : Fin 1 => input p))) =
      2 * (P p).edges.card)
    (hsize' : ∀ p, (P p).edges.card = size (input p))
    {s sMax c δ K : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c)
    (hδ : 0 < δ) (hK : 0 ≤ K)
    (mass : ∀ p, NativeUnaryQuarticHistoryAt (input p) → ℝ≥0∞)
    (activity : TorusFirstTreesInput T J → ℝ≥0∞) (B v : ℝ≥0∞)
    (hm : ∀ p h, mass p h ≤ ENNReal.ofReal K * activity (input p))
    (g : Pt → ℝ) (hg : Summable g) (hg₀ : ∀ z, 0 ≤ g z)
    (pin : HexVertex) (x : ∀ p, NativeUnaryQuarticHistoryAt (input p) → HexVertex)
    (hx : ∀ p h, quotientHex (rgPeriodLattice T.basis) (x p h) ∈
      torusFirstTreesInputSupport (input p))
    (hB : ∀ q, (∑' p, if q ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp ((2*δ) * (size p : ℝ))) * activity p) *
        TiltedIsing.Impl.rootedTreeExpWeight v (torusFirstTreesInputSupport p) else 0) ≤ B) :
    (∑' h : Σ p, NativeUnaryQuarticHistoryAt (input p),
      (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength (P h.1)))) * mass h.1 h.2) *
        ENNReal.ofReal (g (torusFirstStepModeCoordinates ((x h.1 h.2).1 - pin.1)))) ≤
      ENNReal.ofReal (K * (384 / δ^4 * Real.exp (c^2 * sMax / (2*δ)))) *
        (B * ENNReal.ofReal (4 * ∑' z, g z)) := by
  let C := ENNReal.ofReal (K * (384 / δ^4 * Real.exp (c^2 * sMax / (2*δ))))
  let pin' := quotientHex (rgPeriodLattice T.basis) pin
  let L := vacuumShortSupportLine T g pin'
  let A p := ENNReal.ofReal (Real.exp ((2*δ) * (size p : ℝ))) * activity p
  let W p := A p * TiltedIsing.Impl.rootedTreeExpWeight v (torusFirstTreesInputSupport p)
  let F p := W p * ∑ q ∈ torusFirstTreesInputSupport p, L q
  have hW (p : TorusFirstTreesInput T J) : A p ≤ W p := by
    apply le_mul_of_one_le_right bot_le
    unfold TiltedIsing.Impl.rootedTreeExpWeight
    rw [← EReal.exp_zero]
    exact EReal.exp_monotone (EReal.coe_ennreal_nonneg _)
  have hbase : (∑' p, F p) ≤ B * ENNReal.ofReal (4 * ∑' z, g z) :=
    physicalT3_uvPrimitiveRootProfile_sum_le A v B g hg₀ hg pin' hB
  rw [ENNReal.tsum_sigma']
  refine le_trans (b := ∑' p, C * F (input p)) ?_ ?_
  · apply ENNReal.tsum_le_tsum
    intro p
    let U := ∑ q ∈ torusFirstTreesInputSupport (input p), L q
    have hline (h : NativeUnaryQuarticHistoryAt (input p)) :
        ENNReal.ofReal (g (torusFirstStepModeCoordinates ((x p h).1 - pin.1))) ≤ U := by
      have H := PhysicalT3Successor.uvPinnedProfile_le_periodizedSupportLine T g hg hg₀ pin (x p h)
      rw [Real.norm_of_nonneg (hg₀ _)] at H
      exact H.trans (Finset.single_le_sum (fun _ _ => bot_le) (hx p h))
    have hfibre :
        (∑' h, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength (P p)))) *
          mass p h) ≤ C * A (input p) := by
      have H := nativeUnaryQuarticHistoryAt_sum_le_of_sizeReserve (input p) (P p) (hsize p)
        hs hMax hc hδ hK (mass p) (activity (input p)) (hm p)
      rw [hsize'] at H
      exact H
    calc
      _ ≤ ∑' h, (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength (P p)))) *
          mass p h) * U := ENNReal.tsum_le_tsum fun h => mul_le_mul_of_nonneg_left (hline h) bot_le
      _ = (∑' h, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength (P p)))) *
          mass p h) * U := ENNReal.tsum_mul_right
      _ ≤ (C * A (input p)) * U := mul_le_mul_of_nonneg_right hfibre bot_le
      _ ≤ C * F (input p) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW (input p)) bot_le) bot_le
  · exact (ENNReal.tsum_comp_le_tsum_of_injective hinj (fun p => C * F p)).trans (by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hbase bot_le)

end TiltedIsing.Impl.RG.Packet3
