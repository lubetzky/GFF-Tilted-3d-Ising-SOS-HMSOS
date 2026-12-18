-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthLocalActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchRegularActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthLocalActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySlopeSlice

/-! # Fixed complete-label slices for an empty local birth -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5InputComponent

private theorem pinned_kernel_sum {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {n : ℕ} (hn : 2 ≤ n) (l : Fin n → JetLeg) (i : Fin n)
    (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s) (hK : wickJoinedNormAt K κ b s < ⊤) :
    (∑' x : {x : Fin n → Pt // x i = 0},
      ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
        ‖K.value n l x.val‖ₑ) = ENNReal.ofReal (wickChildLabelBudget K κ s l) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = (d + 1) + 1 := ⟨n - 2, by omega⟩
  rw [item5OrdinaryReanchor_weightedTsum i κ s l (fun x => ‖K.value _ l x‖ₑ)
    (item5_ordinaryEnorm_translate K _ l)]
  change _ = ENNReal.ofReal (wickChildLabelSlice K κ s l).toReal
  rw [ENNReal.ofReal_toReal (wickChildLabelSlice_lt_top_of_joinedNormAt_lt_top K κ b s hb hs hK d l).ne]
  have hm : ‖(s : ℂ) ^ jetWordOrder l‖ = s ^ jetWordOrder l := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
  unfold wickChildLabelSlice
  apply tsum_congr
  intro x
  simp only [JetKernel.rescaleJets, norm_mul, hm]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private theorem WickSineLeaf.positions_eq_zero_of_pinned_center {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {i : Fin (r + 1)} (L : WickSineLeaf a i) (p : Fin (a.words i).length)
    (x : {x : Fin (a.words i).length → Pt // x p = 0})
    (h : x.val L.moving = x.val L.fixed) : x.val = 0 := by
  have hcases (k : Fin (a.words i).length) : k = L.fixed ∨ k = L.moving := by
    have hn := fun he => L.fixed_ne_moving (Fin.cast_injective L.length_eq he)
    have hw (u v w : Fin 2) (hne : v ≠ w) : u = v ∨ u = w := by
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
    rcases hw (Fin.cast L.length_eq k) (Fin.cast L.length_eq L.fixed)
      (Fin.cast L.length_eq L.moving) hn with he | he
    · exact Or.inl (Fin.cast_injective L.length_eq he)
    · exact Or.inr (Fin.cast_injective L.length_eq he)
  have hv k : x.val k = x.val L.fixed := by
    rcases hcases k with rfl | rfl
    · rfl
    · exact h
  exact funext fun k => (hv k).trans ((hv p).symm.trans x.property)

private theorem orientedSlope_labels {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {i : Fin (r + 1)} {α : Fin (q + q + n) → JetLeg}
    {w ax : Fin 2} {L : WickSineLeaf a i}
    (hL : item5OrientedSlope a i α w ax = some L) :
    let l := α ∘ (a.words i).get
    (∃ e : Fin (a.words i).length ≃ Fin 2, l = jetQuadraticWord w JetMultiIndex.zero ∘ e) ∧
      jetWordOrder l = 0 ∧ ‖L.amplitude‖ₑ = 1 := by
  intro l
  obtain ⟨_, _, hc, hword⟩ := item5OrientedSlope_spec hL
  let e := (finCongr L.length_eq).trans L.order.symm
  have he : l = jetQuadraticWord w JetMultiIndex.zero ∘ e := by
    funext k
    have hk := congrFun hword (L.order.symm (Fin.cast L.length_eq k))
    simpa only [e, l, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self, Function.comp_apply,
      Equiv.trans_apply, finCongr_apply] using hk
  refine ⟨⟨e, he⟩, ?_, ?_⟩
  · rw [he]
    apply Finset.sum_eq_zero
    intro k _
    change (jetQuadraticWord w JetMultiIndex.zero (e k)).2.order = 0
    generalize e k = f
    fin_cases f <;> simp [jetQuadraticWord, JetMultiIndex.zero, JetMultiIndex.order]
  · rw [← ofReal_norm, L.norm_amplitude, hc]
    simp

/-- For a fixed complete label the fresh local coefficient costs its
ordinary pinned slice or the signed slope slice, with one radius
charged for the moved slot. -/
theorem item5_birthLocal_pinned_sum_le {D : KernelChart} {j r q n : ℕ}
    (H K : Hist (j + 1)) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (hζ : 1 + KernelChart.z H ≠ 0) (hξ : 1 + KernelChart.z K ≠ 0)
    (hζmax : ‖1 + KernelChart.z H‖ ≤ 2)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (hi : 2 ≤ (a.words i).length)
    (p : Fin (a.words i).length) (kind : Item5InputComponent)
    (α : Fin (q + q + n) → JetLeg) (κ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    let l := α ∘ (a.words i).get
    let t := (a.words i).length
    let V := Item5CenteredState.localState D
    let L := (item5CenteredChild a mask (V.component H Γ [] kind) i (fun k => (α k, 0))).1
    let G (x : Fin t → Pt) :=
      let z := item5CentresForChild a i α (fun k => (l k, x k))
      if keep [] then ‖(item5CenteredChild a mask (V.component K Γ' [] kind) i z).2 -
        (item5CenteredChild a mask (V.component H Γ [] kind) i z).2‖ₑ else 0
    ENNReal.ofReal (L.elim 1 (fun _ => R)) *
      (∑' x : {x : Fin t → Pt // x p = 0},
        ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
          G x.val) ≤
      ‖ζ⁻¹ ^ (t / 2)‖ₑ * (if mask i l then
        ENNReal.ofReal (birthLocalLabelSlice D H K κ R keep kind l) else 0) := by
  intro s ζ l t V L G
  let U := birthLocalKernel D H K kind
  let S := birthLocalSlope D H K kind
  let z (x : Fin t → Pt) := item5CentresForChild a i α (fun k => (l k, x k))
  let weight (x : Fin t → Pt) :=
    ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hlegs (x : Fin t → Pt) : Prod.fst ∘ z x = α := rfl
  have hpos (x : Fin t → Pt) (k : Fin t) : (z x ((a.words i).get k)).2 = x k := by
    unfold z
    rw [item5CentresForChild_word]
  have hL : L = S.bind (fun d => item5OrientedSlope a i α d.1.1 d.1.2) := by
    cases kind <;> simp only [L, S, V, Item5CenteredState.component, birthLocalSlope, item5CenteredChild,
      Option.bind, Function.comp_def]
    case oldSlope w axis => cases item5OrientedSlope a i α w axis <;> rfl
    case kinetic w axis => cases item5OrientedSlope a i α w axis <;> rfl
  have hG (x : Fin t → Pt) :
      G x = if keep [] then
        ‖(item5CenteredChild a mask ⟨(U.normalize ζ).value, S.map fun v => (v.1, ζ⁻¹ * v.2)⟩ i
          (z x)).2‖ₑ else 0 := by
    exact congrArg (fun c : ℂ => if keep [] then ‖c‖ₑ else 0)
      (birthLocal_centered_sub D (Nat.succ_ne_zero j) H K Γ Γ' hζ hξ a mask i kind (z x))
  change ENNReal.ofReal (L.elim 1 (fun _ => R)) *
    (∑' x : {x : Fin t → Pt // x p = 0}, weight x.val * G x.val) ≤ _
  by_cases hk : keep []
  swap
  · simp [G, birthLocalLabelSlice, hk]
  by_cases hm : mask i l
  swap
  · have hz (x : Fin t → Pt) : G x = 0 := by
      rw [hG, ite_eq_left hk]
      unfold item5CenteredChild
      simp only [show (fun k => (z x ((a.words i).get k)).1) = l from rfl, hm, false_and, ite_false]
      split <;> (try split) <;> simp
    simp [hz, hm]
  rw [ite_eq_left hm, hL]
  cases hS : S with
  | none =>
    have hloc (x : Fin t → Pt) : G x = ‖ζ⁻¹ ^ (t / 2)‖ₑ * ‖U.value t l x‖ₑ := by
      rw [hG, ite_eq_left hk]
      simp only [hS, Option.map, item5CenteredChild, show (fun k => (z x ((a.words i).get k)).1) = l from rfl,
        hm, ite_true, JetKernel.normalize, enorm_mul]
      rw [show (fun k => (z x ((a.words i).get k)).2) = x from funext (hpos x)]
    simp_rw [hloc, mul_left_comm (weight _), ENNReal.tsum_mul_left]
    simp only [Option.bind, Option.elim, ENNReal.ofReal_one, one_mul]
    have hJ := (birthLocalKernel_joined_le D H K κ b hζmax kind).trans_lt ENNReal.ofReal_lt_top
    rw [pinned_kernel_sum U hi l p κ b s hb hs hJ]
    have hS' : birthLocalSlope D H K kind = none := hS
    simp only [birthLocalLabelSlice, hk, ite_true, hS']
    rfl
  | some d =>
    rcases d with ⟨⟨w, ax⟩, c⟩
    simp only [Option.bind]
    cases ho : item5OrientedSlope a i α w ax with
    | none =>
      have hz (x : Fin t → Pt) : G x = 0 := by
        rw [hG, ite_eq_left hk]
        simp only [hS, Option.map, item5CenteredChild, hlegs, ho, enorm_zero]
      simp [hz]
    | some leaf =>
      obtain ⟨perm, horder, hamp⟩ := orientedSlope_labels ho
      have hz (x : {x : Fin t → Pt // x p = 0}) :
          G x.val = if x.val = 0 then ‖ζ⁻¹ * c‖ₑ else 0 := by
        rw [hG, ite_eq_left hk]
        simp only [hS, Option.map, item5CenteredChild, hlegs, ho,
          show (fun k => (z x.val ((a.words i).get k)).1) = l from rfl, hm, true_and, hpos]
        have hc : x.val leaf.moving = x.val leaf.fixed ↔ x.val = 0 :=
          ⟨leaf.positions_eq_zero_of_pinned_center p x, fun hx => by rw [hx]; rfl⟩
        rw [if_congr hc rfl rfl]
        split_ifs <;> simp [enorm_mul, hamp]
      have hw : weight 0 = 1 := by
        have hd : t ≤ 4 := by change (a.words i).length ≤ 4; rw [leaf.length_eq]; decide
        unfold weight
        rw [horder, pow_zero, one_mul, wickSpatialLength_sites_eq_of_degree_le_four hd s hs.le]
        simp [jetPositionDiameter, rgIntegerDisplacement]
      let x₀ : {x : Fin t → Pt // x p = 0} := ⟨0, rfl⟩
      have hsum :
          (∑' x : {x : Fin t → Pt // x p = 0}, weight x.val * G x.val) = ‖ζ⁻¹ * c‖ₑ := by
        rw [tsum_eq_single x₀]
        · have he := hz x₀
          change G 0 = _ at he
          rw [show x₀.val = 0 from rfl, hw, one_mul, he, ite_eq_left (show x₀.val = 0 from rfl)]
        · intro x hx
          have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
          simp [hz, hx']
      rw [hsum]
      have hS' : birthLocalSlope D H K kind = some ((w, ax), c) := hS
      have hp : ∃ e : Fin t ≃ Fin 2, l = jetQuadraticWord w JetMultiIndex.zero ∘ e := perm
      simp only [birthLocalLabelSlice, hk, ite_true, hS', wickSineSlopeLabelSlice,
        Option.elim_some, enorm_mul]
      rw [ite_eq_left hp]
      have ht : t = 2 := leaf.length_eq
      rw [show t / 2 = 1 from congrArg (· / 2) ht, pow_one,
        ENNReal.ofReal_mul hR, ofReal_norm]
      exact le_of_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Packet3
