-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlanePinnedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongConvolution
import Mathlib.Tactic

/-! # Long mass on the original independent plane position window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- A retained or omitted long subwindow at one fixed plane quartic
history has the pinned convolution bound. Reindex only the outgoing
positions, leaving the original signed BBF coefficient in each term. -/
theorem physicalT3_planeUnaryUVOrder_pinnedWindowMass_le_of_test
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    {n d : ℕ} (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput)
    (U : (Fin 4 → Fin (2*d)) → Finset (Fin (2*d)))
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (P : ↥inputs) (h : PlaneUnaryQuarticHistoryAt P.val)
    (κ s c R : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    let words := vacuumBarePlanarWords (fun _ : Fin 1 => P.val)
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => !(label l).2) h.val.1.val
    ∀ e : Fin 4 ≃ Fin (firstTreeRoleCount role .external),
      let src i := label (firstTreeRoleExternalSlot role h.val.1.property (e i))
      let p i := torusFirstStepModeCoordinates (src i).1
      (∀ i, (src i).2 = (![false,true,false,true] : Fin 4 → Bool) i) →
      let fast := physicalVacuumNativeLatticeRow S.family S.member O 0
      let f := K.externalKernel S.member
      let g z := firstIntegrationSpatialWeight ((κ+c) * Real.sqrt s) z * ‖f z‖
      Summable g →
      let emit := uvUnaryPlaneWindowEmit site sites (Real.sqrt C.scale : ℂ) f
      let covariance : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun a b => fast (site a - site b))
      let rows z := physicalT3PlaneOuterOrderRows D β ξ K.weights covariance loc emit inputs 0 [] (U z)
      let history (z : Fin 4 → Fin (2*d)) :
          PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P.val) d :=
        ⟨h.val.1, h.val.2.1, h.val.2.2.1, z ∘ e.symm⟩
      let out (z : Fin 4 → Fin (2*d)) (i : Fin 4) := firstTreeWindowOutput sites d (z i)
      ∀ (W : Finset (Fin 4 → Fin (2*d))),
        (∀ z ∈ W, ∀ i, (out z i).1 = if (src i).2 then 1 else 0) →
        (∀ z ∈ W, torusFirstStepModeCoordinates (out z 0).2 = 0) →
        (∀ z ∈ W, R ≤ physicalT3UnaryPlaneUVLength sites (fun _ => P.val) (history z)) →
        ∀ (test : (Fin 4 → Fin (2*d)) → ℂ) {M : ℝ}, 0 ≤ M →
          (∀ z ∈ W, ‖test z‖ ≤ M) →
          (∑ z ∈ W, ENNReal.ofReal
            (jetPositionWeight κ s ![0,torusFirstStepModeCoordinates (out z 1).2] *
              ‖test z * (rows z).amplitude ⟨(fun _ => P), Fin.elim0, history z⟩‖)) ≤
            ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R)) *
              (M * Real.exp ((κ+c) * Real.sqrt (s * vacuumInputConnectingLength P.val)) *
                g (p 0) * (∑' z, g z)^3)) *
              uvUnaryPlaneQuarticMass D β ξ K.weights fast P.val h := by
  intro words label role e src p hcolour fast f g hg emit covariance rows history out W hout hpin hlong test M hM htest
  let v (i : Fin 4) : ↥(P.val.support : Set HexVertex) :=
    ⟨src i, (vacuumPlanar_bareWords_mem_iff_support (fun _ : Fin 1 => P.val) 0 (src i)).mp
      (List.get_mem _ _)⟩
  let δ (x : Fin 3 → Pt) : Fin 4 → Pt := ![p 0,x 0-p 1,p 2-x 1,x 2-p 3]
  let I := {x : Fin 3 → Pt // R ≤ vacuumInputConnectingLength P.val +
    ∑ i, firstIntegrationLatticeLength (δ x i)}
  let x (z : ↥W) (i : Fin 3) := torusFirstStepModeCoordinates (out z.val i.succ).2
  have hout' (z : ↥W) (i : Fin 4) :
      firstTreeWindowOutput sites d ((history z.val).2.2.2 (e i)) = out z.val i := by
    simp only [history, Function.comp_apply, Equiv.symm_apply_apply, out]
  have hlen (z : ↥W) : R ≤ vacuumInputConnectingLength P.val +
      ∑ i, firstIntegrationLatticeLength (δ (x z) i) := by
    have he := physicalT3_planeUnaryUVLength_eq_pinned sites P.val (history z.val) e hcolour
      ((congrArg (fun w : FieldOccurrence => torusFirstStepModeCoordinates w.2) (hout' z 0)).trans
        (hpin _ z.property))
    simp only [hout'] at he
    exact (hlong _ z.property).trans_eq he
  let ix (z : ↥W) : I := ⟨x z, hlen z⟩
  have hi : Function.Injective ix := by
    intro a b hab
    let col (i : Fin 4) : Fin 4 := if (src i).2 then 1 else 0
    let u (z : ↥W) : {q : Fin 4 → Fin (2*d) //
        (∀ i, (firstTreeWindowOutput sites d (q i)).1 = col i) ∧
        torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (q 0)).2 = 0} :=
      ⟨z.val, hout _ z.property, hpin _ z.property⟩
    have h := uvUnaryPlaneWindow_pin_injective sites col 0 (a₁ := u a) (a₂ := u b)
      (congrArg Subtype.val hab)
    exact Subtype.ext (show (u a).val = (u b).val from congrArg Subtype.val h)
  let mass := uvUnaryPlaneQuarticMass D β ξ K.weights fast P.val h
  let b (u : I) := jetPositionWeight κ s ![0,u.val 0] * ‖(M : ℂ) * ∏ i, f (δ u.val i)‖
  have hpoint (z : ↥W) :
      ENNReal.ofReal (jetPositionWeight κ s ![0,torusFirstStepModeCoordinates (out z.val 1).2] *
        ‖test z.val * (rows z.val).amplitude ⟨(fun _ => P), Fin.elim0, history z.val⟩‖) ≤
      ENNReal.ofReal (b (ix z)) * mass := by
    have ht := physicalT3_planeUnaryUVOrder_pinnedRowMass_le_of_test
      D β ξ S O K site loc sites inputs (U z.val) hsite P (history z.val) (test z.val)
      (htest _ z.property) e hcolour
      ((congrArg (fun w : FieldOccurrence => torusFirstStepModeCoordinates w.2) (hout' z 0)).trans
        (hpin _ z.property))
    have hh : uvUnaryPlaneQuarticForgetOutput (history z.val) h.property.1 = h := by
      apply Subtype.ext
      exact congrArg (fun a =>
        (⟨h.val.1, h.val.2.1, h.val.2.2.1, a⟩ :
          PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P.val) 1))
        (funext fun i => (h.property.2 i).symm)
    simp only [hout', hh] at ht
    let J := jetPositionWeight κ s ![0,torusFirstStepModeCoordinates (out z.val 1).2]
    have hJ : 0 ≤ J := Real.exp_nonneg _
    let value := ‖test z.val * (rows z.val).amplitude ⟨(fun _ => P), Fin.elim0, history z.val⟩‖
    change ENNReal.ofReal value ≤
      ENNReal.ofReal M * (mass * ENNReal.ofReal (∏ i, ‖f (δ (x z) i)‖)) at ht
    change ENNReal.ofReal (J * value) ≤ ENNReal.ofReal (b (ix z)) * mass
    rw [ENNReal.ofReal_mul hJ]
    refine (mul_le_mul' le_rfl ht).trans_eq ?_
    have hb : b (ix z) = J * (M * ∏ i, ‖f (δ (x z) i)‖) := by
      change _ * ‖(M : ℂ) * ∏ i, f (δ (x z) i)‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM, norm_prod]
      rfl
    rw [hb, ENNReal.ofReal_mul hJ, ENNReal.ofReal_mul hM]
    ac_rfl
  have hb := physicalT3_uvPinnedKernel_long_mass_le_of_factorBound R f κ s c hκ hs hc
    P.val v (fun _ => (M : ℂ)) hM
    (fun _ => by rw [Complex.norm_real, Real.norm_of_nonneg hM]) hg
  have hb' : Summable b ∧ (∑' i, b i) ≤ _ := hb
  calc
    _ ≤ ∑ z : ↥W, ENNReal.ofReal (b (ix z)) * mass := by
      rw [← Finset.sum_attach]
      exact Finset.sum_le_sum fun z _ => hpoint z
    _ ≤ ∑' u : I, ENNReal.ofReal (b u) * mass := by
      rw [← tsum_fintype (L := SummationFilter.unconditional ↥W)]
      exact ENNReal.tsum_comp_le_tsum_of_injective hi (fun u => ENNReal.ofReal (b u) * mass)
    _ = ENNReal.ofReal (∑' u : I, b u) * mass := by
      rw [ENNReal.tsum_mul_right]
      have hb₀ (u : I) : 0 ≤ b u := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
      exact congrArg (· * mass) (ENNReal.ofReal_tsum_of_nonneg hb₀ hb'.1).symm
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hb'.2) le_rfl

/-- At a unary empty-word plane vertex the permutation and the entire
ordered child word determine the address, including the contracted
positions. The upper sum therefore carries no additional spatial
multiplicity at a specified child word and permutation. -/
theorem physicalT3_planeUnaryVertex_injective_orderedChild
    {q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    Function.Injective (fun v : PhysicalT3ProductionVertex a [] S =>
      (v.2.1, physicalT3PlaneChildWord α x v 0)) := by
  intro v v' hv
  have hz : v.2.2.1 = v'.2.2.1 := by
    apply Subtype.ext
    funext i
    let j : Fin (q + q + n) := Fin.castAdd n i
    obtain ⟨k,hk⟩ := a.exists_word_slot j
    have hk' : ∃ k : Fin (a.words 0).length, (a.words 0).get k = j := by
      rw [← Subsingleton.elim (a.owner j) (0 : Fin 1)]
      exact ⟨k,hk⟩
    obtain ⟨k,hk⟩ := hk'
    have h := congrFun (congrArg Prod.snd hv) k
    simpa only [physicalT3PlaneChildWord, physicalT3PlaneOccurrences, Function.comp_apply,
      hk, j, jetKernelOneStepOccurrences, Fin.append_left] using h
  let historySubsingleton : Subsingleton (JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
    ⟨by
      rintro ⟨t, u⟩ ⟨t', u'⟩
      have empty (s : {S // S ∈ wickSpanningTrees (V := Fin 1)}) : s.val = ∅ :=
        Finset.card_eq_zero.mp (by simpa using wickSpanningTrees_card s.property)
      have ht : t = t' := Subtype.ext ((empty t).trans (empty t').symm)
      subst t'
      have hlen : t.val.toList.length = 0 := by rw [Finset.length_toList, empty, Finset.card_empty]
      let historyValueSubsingleton : Subsingleton (ContractionHistory q t.val.toList.length) := by
        rw [hlen]
        exact inferInstanceAs (Subsingleton Unit)
      have hu : u = u' := Subtype.ext (Subsingleton.elim _ _)
      rw [hu]⟩
  have hp : v.2.1 = v'.2.1 :=
    congrArg (fun w : Equiv.Perm (Fin n) × (Fin (a.words 0).length → JetLeg × Pt) => w.1) hv
  exact Prod.ext (Subsingleton.elim _ _) (Prod.ext hp (Prod.ext hz (Subsingleton.elim _ _)))

end TiltedIsing.Impl.RG.Packet3
