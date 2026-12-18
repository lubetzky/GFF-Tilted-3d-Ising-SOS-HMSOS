-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordVacuumHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumSpatialMass
import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationFactorials
import Mathlib.Tactic

/-! # Joint absolute mass for all vacuum source words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem allWord_vacuum_childEngineering
    {s Ci Cg ρ : ℝ} (hs : 0 < s) (hCg : 0 < Cg) (hρ : 0 < ρ)
    {r q : ℕ} (hq : r ≤ q) (f : Fin (r+1) → ℕ) (hf : (∑ i, f i) = q+q)
    (b : Fin (r+1) → ℝ) :
    ((Cg*s)^(q-r) * (Ci*s)^r * (∏ i, (s^2 / (ρ*Real.sqrt s)^f i) * b i)) / (s^2)^r =
      s^2 * (Ci/Cg)^r * ∏ i, (Real.sqrt Cg/ρ)^f i * b i := by
  have hline : (Cg*s)^(q-r) * (Ci*s)^r = (Ci/Cg)^r * (Cg*s)^q := by
    have he : (Ci/Cg)^r * (Cg*s)^r = (Ci*s)^r := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [← he]
    calc
      _ = (Ci/Cg)^r * ((Cg*s)^(q-r) * (Cg*s)^r) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hq]
  rw [hline]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,hf]
  have hSexp : (∑ _ : Fin (r+1), (2 : ℕ)) = 2*(r+1) := by simp [Nat.mul_comm]
  have hsqrt : Real.sqrt s ^ (q+q) = s^q := by
    rw [← two_mul, pow_mul, Real.sq_sqrt hs.le]
  have hGram : Real.sqrt Cg ^ (q+q) = Cg^q := by
    rw [← two_mul, pow_mul, Real.sq_sqrt hCg.le]
  rw [div_pow (Real.sqrt Cg),hGram,mul_pow ρ (Real.sqrt s),hsqrt,mul_pow Cg s,
    hSexp,pow_mul s 2,pow_succ (s^2)]
  field_simp <;> ring

/-- The absolute vacuum row, with the original connected-order and
source-allocation factorials. The image tuple and complete internal
jet word are both retained in the row address. -/
@[expose] noncomputable def allWord_vacuumImageRow
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (r : ℕ) (owner : Fin (m+1) → Fin (r+1)) (degree : Fin (r+1) → ℕ)
    (u : (Fin m → rgPeriodLattice T.basis) × BulkVacuumDegreeRows (r := r) degree) : ℝ :=
  let d := u.2.1.val
  let z := u.2.2.1
  let h := u.2.2.2
  let child (i : Fin (r+1)) := U (bulkVacuumAllocatedWord owner i
    (fun j => vacuumLiftedSourceEdge T w u.1 j.val))
  sourceAllocationFactor owner / ((r+1).factorial : ℝ) *
    ‖correctionRetainedHistoryRow d.family g.value (sourceRGRawMaskedInput d.family d.mask child)
        (fun j => (Fin.cast d.vacuum j).elim0) (fun j => (Fin.cast d.vacuum j).elim0) (z,h)‖

/-- Pointwise domination of the native input transfers to every
allocated vacuum history with its original prefactor. -/
theorem allWord_vacuumImageRow_le_of_inputDom
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U B : SourceWord → Raw)
    (hU : ∀ w n a z, ‖U w n a z‖ ≤ ‖B w n a z‖)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (r : ℕ) (owner : Fin (m+1) → Fin (r+1)) (degree : Fin (r+1) → ℕ)
    (u : (Fin m → rgPeriodLattice T.basis) × BulkVacuumDegreeRows (r := r) degree) :
    allWord_vacuumImageRow g U T w r owner degree u ≤
      allWord_vacuumImageRow g B T w r owner degree u := by
  simp only [allWord_vacuumImageRow,correctionRetainedHistoryRow,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sourceAllocationFactor_le_one owner).1 (by positivity))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold jetKernelOneStepInputProduct sourceRGRawMaskedInput
  rw [norm_prod,norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  split
  · exact hU _ _ _ _
  · rfl

private theorem allWord_allocatedWord_eq_subword {m r : ℕ} (v : Fin m → CoefficientRgEdge)
    (owner : Fin m → Fin (r+1)) (i : Fin (r+1)) :
    bulkVacuumAllocatedWord owner i (fun j => v j.val) =
      subword (List.ofFn v) (fun j => owner (Fin.cast List.length_ofFn j)) i := by
  rw [emittedNative_subword_ofFn v owner i]
  unfold bulkVacuumAllocatedWord sourceAllocatedDirections
  rw [show (List.ofFn fun j => (owner j,v j)) =
    (List.ofFn (id : Fin m → Fin m)).map (fun j => (owner j,v j)) from
    List.ofFn_comp' (id : Fin m → Fin m) (fun j => (owner j,v j)),List.filterMap_map]
  apply congrArg (fun f : Fin m → Option CoefficientRgEdge => List.filterMap f (List.ofFn id))
  funext j
  by_cases hj : owner j = i <;> simp [Function.comp_apply,hj]

private theorem allWord_allocationFactor_cast {m n r : ℕ} (hlen : m = n) (owner : Fin n → Fin r) :
    sourceAllocationFactor (fun j : Fin m => owner (Fin.cast hlen j)) = sourceAllocationFactor owner := by
  subst n
  simp only [Fin.cast_eq_self]

private theorem allWord_vacuumBBFRow_norm_eq_history {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw) (e : SourceWord)
    (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin e.length → Fin (r+1))
    (z : BulkVacuumOccurrences d) (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    ‖bulkVacuumBBFRow g B e ⟨r,d,owner,z,h⟩‖ =
      (sourceAllocationFactor owner / ((r+1).factorial : ℝ)) *
      ‖correctionRetainedHistoryRow d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (fun i => B (subword e owner i)))
        (fun j => (Fin.cast d.vacuum j).elim0) (fun j => (Fin.cast d.vacuum j).elim0) (z,h)‖ := by
  let c := ((r+1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹ *
    ∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ)
  have hc : ‖c‖ = sourceAllocationFactor owner / ((r+1).factorial : ℝ) := by
    unfold c
    rw [mul_assoc, ← sourceAllocationFactor_eq_subword e owner, norm_mul,norm_inv,
      Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg (sourceAllocationFactor_le_one owner).1,
      div_eq_mul_inv,mul_comm]
  simp only [bulkVacuumBBFRow,correctionRetainedHistoryRow]
  change ‖(c * _) * _‖ = _
  rw [mul_assoc c,norm_mul c,hc]

/-- The absolute row on the degree carrier is precisely the original
BBF row on the lifted ordered word. The enumeration of each owner
fibre is unchanged by writing the word as a list. -/
theorem allWord_vacuumImageRow_eq_norm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (r : ℕ) (owner : Fin (m+1) → Fin (r+1)) (degree : Fin (r+1) → ℕ)
    (u : (Fin m → rgPeriodLattice T.basis) × BulkVacuumDegreeRows (r := r) degree) :
    let e := List.ofFn (vacuumLiftedSourceEdge T w u.1)
    let f (j : Fin e.length) := owner (Fin.cast List.length_ofFn j)
    allWord_vacuumImageRow g B T w r owner degree u =
      ‖bulkVacuumBBFRow g B e ⟨r,u.2.1.val,f,u.2.2⟩‖ := by
  intro e f
  have hAlloc : sourceAllocationFactor f = sourceAllocationFactor owner :=
    allWord_allocationFactor_cast List.length_ofFn owner
  have hKernel :
      (fun i => B (bulkVacuumAllocatedWord owner i (fun j => vacuumLiftedSourceEdge T w u.1 j.val))) =
        fun i => B (subword e f i) :=
    funext fun i => congrArg B (allWord_allocatedWord_eq_subword (vacuumLiftedSourceEdge T w u.1) owner i)
  rw [allWord_vacuumBBFRow_norm_eq_history g B e r u.2.1.val f u.2.2.1 u.2.2.2,hAlloc]
  unfold allWord_vacuumImageRow
  dsimp only
  rw [hKernel]

/-- The complete native vacuum series obeys one geometric word bound
on a fixed ordinary degree margin. The source scaling spends the
length of each child word, whose sum is exactly the original length. -/
theorem allWord_vacuumImageWeightedMass_le_of_inputReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ t x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (ht : 0 < t) (hsmall : 2*(Ci/Cg)*x < 1)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (hAs : Summable A) (hAx : (∑' k, A k) ≤ x)
    (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hInput : ∀ {m : ℕ} (typ : Fin m → Fin 3) k,
      let child := correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s)^(k+2) / s^2) * (∑' z, child z) ≤ t⁻¹^m * A k)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge)
    (weight : (Fin m → rgPeriodLattice T.basis) → ℝ) (hWeight₀ : ∀ γ, 0 ≤ weight γ)
    (hWeight : ∀ γ (v : Pt), weight γ ≤ Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range fun j =>
        rgIntegerDisplacement (selectedPatchFourierCoord (vacuumLiftedSourceEdge T w γ j).1+v))))) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let I := Σ r : ℕ, Σ owner : Fin (m+1) → Fin (r+1), Σ degree : Fin (r+1) → ℕ, Γ × BulkVacuumDegreeRows (r := r) degree
    let row (u : I) := weight u.2.2.2.1 * allWord_vacuumImageRow g B T w u.1 u.2.1 u.2.2.1 u.2.2.2
    Summable row ∧ (∑' u, row u) ≤ (s^2*x / (1-2*(Ci/Cg)*x)) * (2/t)^(m+1) := by
  intro Γ I row
  have hs := G.scale_pos
  have hx : 0 ≤ x := (tsum_nonneg hA).trans hAx
  let X (r : ℕ) (_ : Fin (m+1) → Fin (r+1)) (degree : Fin (r+1) → ℕ) :=
    Γ × BulkVacuumDegreeRows (r := r) degree
  have hRow₀ (u : I) : 0 ≤ row u :=
    mul_nonneg (hWeight₀ u.2.2.2.1)
      (mul_nonneg (div_nonneg (sourceAllocationFactor_le_one u.2.1).1 (by positivity)) (norm_nonneg _))
  let C := s^2*t⁻¹^(m+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hDegree (r : ℕ) (owner : Fin (m+1) → Fin (r+1)) (degree : Fin (r+1) → ℕ) :
      let mass (u : X r owner degree) := row ⟨r,owner,degree,u⟩
      Summable mass ∧
        (∑' u, mass u) ≤ sourceAllocationFactor owner * C * (Ci/Cg)^r * ∏ i, A (degree i) := by
    intro mass
    let fac := sourceAllocationFactor owner / ((r+1).factorial : ℝ)
    have hfac : 0 ≤ fac := div_nonneg (sourceAllocationFactor_le_one owner).1 (by positivity)
    let len (i : Fin (r+1)) := Fintype.card {j : Fin (m+1) // owner j = i}
    let eng (k : ℕ) := s^2 / (ρ*Real.sqrt s)^(k+2)
    let N (i : Fin (r+1)) := eng (degree i) * (t⁻¹^(len i) * A (degree i))
    have hEng (k : ℕ) : 0 < eng k := by unfold eng; positivity
    let H := {d : SourceRGVacuumColorDatum (r+1) // d.degree = degree}
    let J (d : H) := JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex
    let base (d : H) (h : J d) (u : Γ × BulkVacuumOccurrences d.val) :=
      weight u.1 * allWord_vacuumImageRow g B T w r owner degree (u.1,⟨d,u.2,h⟩)
    let q := (∑ i, (degree i+2)) / 2
    let W := fac * ((Cg*s)^(q-r)*(Ci*s)^r*(∏ i, N i) / (s^2)^r)
    have hN (i : Fin (r+1)) : 0 ≤ N i :=
      mul_nonneg (hEng (degree i)).le (mul_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) _) (hA _))
    have hW₀ : 0 ≤ W := by
      unfold W
      exact mul_nonneg hfac (div_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ => hN i)) (by positivity))
    have hOne (d : H) (h : J d) : Summable (base d h) ∧ (∑' u, base d h u) ≤ W := by
      let K (i : Fin (r+1)) (a : Fin (d.val.family.words i).length → JetLeg)
          (z : Fin (d.val.family.words i).length → Pt) (v : {j : Fin (m+1) // owner j = i} → CoefficientRgEdge) :=
        if d.val.mask i a then B (bulkVacuumAllocatedWord owner i v) _ a z else 0
      have hK i a z v t : ‖K i a (fun j => z j+t)
          (fun j => ((v j).1 + selectedPatchFourierCoord t,(v j).2))‖ = ‖K i a z v‖ := by
        unfold K
        split_ifs
        · rw [show (fun j => ((v j).1+selectedPatchFourierCoord t,(v j).2)) =
            (fun e : CoefficientRgEdge => (e.1+selectedPatchFourierCoord t,e.2)) ∘ v from rfl,
            bulkVacuumAllocatedWord_map]
          exact hB _ _ _ _ _
        · rfl
      let pin (i : Fin (r+1)) : Fin (d.val.family.words i).length :=
        ⟨0, by rw [d.val.length]; omega⟩
      have hTransfer (k n : ℕ) (hn : n = k+2) (pin₀ : Fin n) (hp : pin₀.val = 0)
          {l : ℕ} (typ : Fin l → Fin 3) :
          Summable (correctionRelativeSourceMass B pin₀ typ κ s) ∧
            (∑' z, correctionRelativeSourceMass B pin₀ typ κ s z) ≤ eng k * (t⁻¹^l * A k) := by
        subst n
        have hpin : pin₀ = (0 : Fin (k+2)) := Fin.ext hp
        subst pin₀
        have h := hInput typ k
        have hb := mul_le_mul_of_nonneg_left h.2 (hEng k).le
        rw [← mul_assoc, show eng k * ((ρ * Real.sqrt s) ^ (k+2) / s^2) = 1 by
          unfold eng; field_simp,one_mul] at hb
        exact ⟨h.1,hb⟩
      have hChild (i : Fin (r+1)) :=
        bulkVacuumRawChild_relativeMass_le_of_orderedMass B κ hs owner d.val i (Prod.snd ∘ w)
          (fun l => eng (degree i) * (t⁻¹^l * A (degree i))) (fun _ typ _ =>
            hTransfer (degree i) (d.val.family.words i).length
              ((d.val.length i).trans (congrArg (fun f => f i+2) d.property)) (pin i) rfl typ)
      let q' := firstTreeRoleCount (jetKernelOneStepInputRole d.val.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.val.color i j))) .fastBlack
      have hDegreeSum : (∑ i, (degree i+2)) = q'+q' :=
        (congrArg (fun e : Fin (r+1) → ℕ => ∑ i, (e i+2)) d.property).symm.trans d.val.sum_degree_eq
      have hq' : q' = q := by
        unfold q
        omega
      let root : Fin (r+1) := owner 0
      have hout := allWord_vacuumHistory_weightedMass_le_of_childMasses G d.val.vacuum d.val.family h
        root pin owner T w K hK weight hWeight₀ hWeight N hChild
      have hlen : h.1.val.toList.length = r := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
      have hCard : Fintype.card {i : Fin (r+1) // i ≠ root} = r := by
        rw [Fintype.card_subtype_compl,Fintype.card_fin]
        simp
      dsimp only at hout
      have hCap := hout.2.trans_eq (show _ =
          (Cg*s)^(q-r)*(Ci*s)^r*(∏ i, N i) / (s^2)^r from by
        change ((Cg*s)^(q'-h.1.val.toList.length) *
            (∏ _ : {i : Fin (r+1) // i ≠ root}, Ci*s) * (∏ i, N i)) / (s^2)^r = _
        rw [hq',hlen,Finset.prod_const,Finset.card_univ,hCard])
      refine ⟨(hout.1.mul_left fac).congr (fun u => ?_),?_⟩
      · unfold base allWord_vacuumImageRow
        exact mul_left_comm fac (weight u.1) _
      · unfold base allWord_vacuumImageRow
        simp_rw [mul_left_comm (weight _)]
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hCap hfac
    let mass' (u : Σ d : H, J d × (Γ × BulkVacuumOccurrences d.val)) := base u.1 u.2.1 u.2.2
    let R : X r owner degree ≃ (Σ d : H, J d × (Γ × BulkVacuumOccurrences d.val)) :=
      { toFun := fun u => ⟨u.2.1,u.2.2.2,u.1,u.2.2.1⟩
        invFun := fun u => (u.2.2.1,⟨u.1,u.2.2.2,u.2.1⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hMass₀ (u) : 0 ≤ mass' u := hRow₀ ⟨r,owner,degree,R.symm u⟩
    have hFib (d : H) : Summable (fun u : J d × (Γ × BulkVacuumOccurrences d.val) => base d u.1 u.2) :=
      (summable_prod_of_nonneg (fun u => hMass₀ ⟨d,u⟩)).mpr ⟨fun h => (hOne d h).1,Summable.of_finite⟩
    have hS : Summable mass' := (summable_sigma_of_nonneg hMass₀).mpr ⟨hFib,Summable.of_finite⟩
    refine ⟨R.summable_iff.mpr hS,?_⟩
    have hb : (∑' u, mass' u) ≤ (Fintype.card H : ℝ) *
        (((r+1).factorial : ℝ) * (∏ i, (4 : ℝ)^(degree i+2)) * W) := by
      rw [hS.tsum_sigma,tsum_fintype]
      calc
        _ ≤ ∑ d : H, ((r+1).factorial : ℝ) * (∏ i, (4 : ℝ)^(degree i+2)) * W := by
          apply Finset.sum_le_sum
          intro d _
          rw [(hFib d).tsum_prod,tsum_fintype]
          refine (Finset.sum_le_sum (fun h _ => (hOne d h).2)).trans ?_
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hW₀
          rw [Fintype.card_eq_nat_card]
          exact_mod_cast (by simpa only [d.property] using sourceRGVacuumHistories_card_le d.val)
        _ = _ := by simp
    have hcolors : (Fintype.card H : ℝ) ≤ ∏ i, (2 : ℝ)^(degree i+2) := by
      rw [Fintype.card_eq_nat_card]
      exact_mod_cast sourceRGVacuumDegreeFiber_card_le degree
    rw [show (∑' u, mass u) = ∑' u, mass' u from R.tsum_eq mass']
    by_cases hH : Nonempty H
    · refine (hb.trans (mul_le_mul_of_nonneg_right hcolors (by positivity))).trans ?_
      obtain ⟨d⟩ := hH
      have hSumEq := (congrArg (fun e : Fin (r+1) → ℕ => ∑ i, (e i+2)) d.property).symm.trans
        d.val.sum_degree_eq
      have hq : (∑ i, (degree i+2)) = q+q := by
        unfold q
        omega
      have hle : r ≤ q := by
        have h : (∑ _ : Fin (r+1), (2 : ℕ)) ≤ ∑ i, (degree i+2) :=
          Finset.sum_le_sum fun i _ => Nat.le_add_left 2 (degree i)
        have he : (∑ _ : Fin (r+1), (2 : ℕ)) = 2*(r+1) := by simp [Nat.mul_comm]
        rw [he,hq] at h
        omega
      have hLen : ∑ i, len i = m+1 := by
        simpa only [len,Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (Equiv.sigmaFiberEquiv owner)
      let b (i : Fin (r+1)) := t⁻¹^(len i) * A (degree i)
      have hb₀ (i : Fin (r+1)) : 0 ≤ b i :=
        mul_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) _) (hA _)
      have hEngineering := allWord_vacuum_childEngineering (Ci := Ci) hs hCg hρ hle
        (fun i => degree i+2) hq b
      have hPow (i : Fin (r+1)) :
          (2 : ℝ)^(degree i+2) * (4 : ℝ)^(degree i+2) * (Real.sqrt Cg/ρ)^(degree i+2) ≤ 1 := by
        rw [← mul_pow, ← mul_pow]
        exact pow_le_one₀ (by positivity) (by linarith only [hτ])
      calc
        _ = sourceAllocationFactor owner * (s^2*(Ci/Cg)^r) *
            (∏ i, (2 : ℝ)^(degree i+2) * (4 : ℝ)^(degree i+2) *
              (Real.sqrt Cg/ρ)^(degree i+2) * b i) := by
          unfold W fac N eng
          rw [show (∏ i, s^2 / (ρ * Real.sqrt s) ^ (degree i+2) * (t⁻¹^len i * A (degree i))) =
            ∏ i, (s^2 / (ρ * Real.sqrt s) ^ (degree i+2)) * b i from rfl]
          rw [show (Cg*s)^(q-r)*(Ci*s)^r*(∏ i, (s^2 / (ρ*Real.sqrt s)^(degree i+2)) * b i) /
            (s^2)^r = _ from hEngineering]
          simp only [Finset.prod_mul_distrib]
          field_simp
        _ ≤ sourceAllocationFactor owner * (s^2*(Ci/Cg)^r) * ∏ i, b i := by
          apply mul_le_mul_of_nonneg_left _ (by positivity [(sourceAllocationFactor_le_one owner).1])
          apply Finset.prod_le_prod₀ (fun i _ => by exact mul_nonneg (by positivity) (hb₀ i))
          intro i _
          exact mul_le_of_le_one_left (hb₀ i) (hPow i)
        _ = _ := by
          unfold b C
          rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hLen]
          ring
    · have he : (Fintype.card H : ℝ) = 0 := by
        letI hEmpty : IsEmpty H := not_nonempty_iff.mp hH
        simp
      refine (hb.trans_eq (by rw [he,zero_mul])).trans ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (sourceAllocationFactor_le_one owner).1 hC)
        (pow_nonneg (div_nonneg hCi hCg.le) _)) (Finset.prod_nonneg fun i _ => hA _)
  have hBound := physicalT2_jointMass_le_of_degreeMass X row hRow₀ hC
    (div_nonneg hCi hCg.le) hx hsmall A hA hAs hAx hDegree
  refine ⟨hBound.1,hBound.2.trans_eq ?_⟩
  unfold C
  rw [div_eq_mul_inv 2,mul_pow]
  ring

/-- The absolute vacuum estimate uses the constant image weight. -/
theorem allWord_vacuumImageMass_le_of_inputReserve
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ t x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ) (hτ : Real.sqrt Cg / ρ ≤ 1/8)
    (ht : 0 < t) (hsmall : 2*(Ci/Cg)*x < 1)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (hAs : Summable A) (hAx : (∑' k, A k) ≤ x)
    (B : SourceWord → Raw)
    (hB : ∀ (v : Pt) w n a z,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖B w n a z‖)
    (hInput : ∀ {m : ℕ} (typ : Fin m → Fin 3) k,
      let child := correctionRelativeSourceMass B (0 : Fin (k+2)) typ κ s
      Summable child ∧
        ((ρ * Real.sqrt s)^(k+2) / s^2) * (∑' z, child z) ≤ t⁻¹^m * A k)
    (T : RGTorusShape) {m : ℕ} (w : Fin (m+1) → CoefficientRgEdge) :
    let Γ := Fin m → rgPeriodLattice T.basis
    let I := Σ r : ℕ, Σ owner : Fin (m+1) → Fin (r+1), Σ degree : Fin (r+1) → ℕ, Γ × BulkVacuumDegreeRows (r := r) degree
    let row (u : I) := allWord_vacuumImageRow g B T w u.1 u.2.1 u.2.2.1 u.2.2.2
    Summable row ∧ (∑' u, row u) ≤ (s^2*x / (1-2*(Ci/Cg)*x)) * (2/t)^(m+1) := by
  simpa only [one_mul] using
    allWord_vacuumImageWeightedMass_le_of_inputReserve G hCi hCg hρ hτ ht hsmall
      A hA hAs hAx B hB hInput T w (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ => Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _)))

end TiltedIsing.Impl.RG.Packet3

