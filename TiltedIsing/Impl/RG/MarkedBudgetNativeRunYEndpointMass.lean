-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYConstruction
public import TiltedIsing.Impl.RG.NativeShellBridge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth
public import TiltedIsing.Impl.RG.RouteBNativeEndpointLaws

import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserve
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialWord
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkSteiner
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointOrigin
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeMarkedMono
import Mathlib.Tactic

/-! # Positive-radius endpoint mass for the prescribed native run -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Lozenge Packet3 Packet8NativeTrajectoryAt TiltedIsing.Impl.Height
open scoped ENNReal NNReal Classical
noncomputable section

local notation "Z" => ℤ × ℤ

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

private theorem packet8YTree_le_of_cover {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    (x : Fin n → Pt) (S : Finset FieldOccurrence)
    (h : ∀ i, ∃ v ∈ S, v.2 = -x i) :
    conditionalRGPositionTreeLength s x ≤ 12 * (Real.sqrt s * anchoredTreeLength S) := by
  obtain ⟨v,hv,_⟩ := h ⟨0,hn⟩
  have hN : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
  let E := (Fintype.equivFin S).symm
  let f (i : Fin (Fintype.card S)) := (E i).val
  have hi : Function.Injective f := Subtype.val_injective.comp E.injective
  have him : Finset.univ.image f = S := by
    ext z
    constructor
    · rintro hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact (E i).property
    · intro hz
      exact Finset.mem_image.mpr ⟨E.symm ⟨z,hz⟩,Finset.mem_univ _,by simp [f]⟩
  let y := fun i => (f i).2
  let N := (LinearIsometryEquiv.neg ℝ (E := ℝ × ℝ)).toIsometryEquiv
  have hsub : wickSpatialSites s x ⊆ (wickSpatialSites s y).image N := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u,hu,hux⟩ := h i
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp
      (show u ∈ Finset.univ.image f by rw [him]; exact hu)
    refine Finset.mem_image.mpr ⟨s • rgIntegerDisplacement (y j),
      Finset.mem_image_of_mem _ (Finset.mem_univ j),?_⟩
    change -(s • rgIntegerDisplacement (y j)) = s • rgIntegerDisplacement (x i)
    change y j = -x i at hux
    rw [hux]
    have he (z : Pt) : rgIntegerDisplacement (-z) = -rgIntegerDisplacement z := by
      ext <;> simp [rgIntegerDisplacement]
    rw [he, smul_neg, neg_neg]
  have hL := initialEndpoint_positionTreeLength_le_support hN s hs.le f hi
  rw [him] at hL
  have hmono := wickSpatialLength_mono hsub
  rw [wickSpatialLength_image_isometry] at hmono
  exact (item5_jointPositionTreeLength_le_cover hn s hs x).trans
    (mul_le_mul_of_nonneg_left (hmono.trans
      ((wickSpatialLength_sites_le_endpointLength hN s hs.le y).trans hL)) (by norm_num))

private theorem packet8YJointWeight_le_of_reserve {n m k : ℕ} {s b ρ V κ D H : ℝ}
    {c a r : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hV : 0 ≤ V) (hκ : 0 ≤ κ) (hH : 0 ≤ H) (hc : b * Real.sqrt s ≤ c)
    (hr : ρ * s ≤ r) (ha : 12 * κ * Real.sqrt s ≤ a)
    (hD : D ≤ 12 * (Real.sqrt s * H)) :
    ρ ^ m * (V * (b ^ n / n.factorial) * s ^ (-engineeringDimension n m) *
      s ^ k * Real.exp (κ * D)) ≤
    (s ^ 2)⁻¹ * (V * c ^ n / n.factorial * r ^ m * Real.exp (a * H)) := by
  have he : s ^ (-engineeringDimension n m) =
      (Real.sqrt s)^n * s^m / s^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le,
      ← Real.rpow_natCast s m, ← Real.rpow_natCast s 2,
      ← Real.rpow_add hs, ← Real.rpow_sub hs]
    congr 1
    unfold engineeringDimension
    push_cast
    ring
  have hex : κ * D ≤ a * H := (mul_le_mul_of_nonneg_left hD hκ).trans
    ((show κ * (12 * (Real.sqrt s * H)) = 12 * κ * Real.sqrt s * H by ring).trans_le
      (mul_le_mul_of_nonneg_right ha hH))
  have hc' : 0 ≤ c := (mul_nonneg hb (Real.sqrt_nonneg _)).trans hc
  have hr' : 0 ≤ r := (mul_nonneg hρ hs.le).trans hr
  rw [he]
  calc
    _ = (s ^ 2)⁻¹ * (V * (b * Real.sqrt s) ^ n / n.factorial * (ρ * s) ^ m *
        Real.exp (κ * D)) * s ^ k := by rw [mul_pow, mul_pow]; ring
    _ ≤ (s ^ 2)⁻¹ * (V * (b * Real.sqrt s) ^ n / n.factorial * (ρ * s) ^ m *
        Real.exp (κ * D)) := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le hs')
    _ ≤ _ := by gcongr

/-- The corrected mass controls Y's positive endpoint after pinning the
first occurrence. The radius and all spatial/source reserves are fixed in the
hypotheses; the resulting bound keeps the necessary factor `s⁻²`. -/
theorem packet8NativeRunY_initialEndpointMass_of_corrected
    {a c K : P188.Pos} {r : ℝ≥0}
    (hP188 : P188.Corrected T a c K r)
    (htr : SourceTranslation T.outer.shell.p
      (fun e => T.correctedSource (e.1 :: e.2)))
    {κ b ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hρ : 0 < ρ) :
    let s := infraredScale T.native.shell 0
    s ≤ 1 → 12 * κ * Real.sqrt s ≤ a.val → b * Real.sqrt s ≤ c.val → ρ * s ≤ r →
    item5EndpointMass (Item5Expansion.positiveWords (packet8NativeRunY T).initial) κ b s ρ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ * (K.val * (d + r))) := by
  intro s hs' ha hc hr
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  let U : PosWord → Raw := fun p => T.correctedSource (p.1 :: p.2)
  have hu : (packet8NativeRunY T).initial = U := funext (packet8NativeRunY_initial T)
  rw [hu,sourceEndpointMass_eq_origin_of_translation htr κ hb.le hs,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (s ^ 2)⁻¹)]
  refine le_trans ?_ (mul_le_mul' le_rfl (hP188.1 r le_rfl))
  unfold P188.mass
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal ((s ^ 2)⁻¹)) )
    (le_iSup _ ((0,0) : FieldOccurrence)))
  rw [ENNReal.tsum_comm (α := ℕ) (β := ℕ)]
  simp_rw [sourceJointCoefficient_tsum_ofReal_norm κ hb.le hs, ← ENNReal.tsum_mul_left]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _)
  apply ENNReal.tsum_le_tsum
  intro m
  apply ENNReal.tsum_le_tsum
  intro n
  rw [ENNReal.tsum_comm (α := Fin n → JetLeg × Pt)]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun e : Fin (m+1) → CoefficientRgEdge => anchor (e 0) = 0)) _)
  apply ENNReal.tsum_le_tsum
  intro e
  let E := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg) (fun _ => Pt)
  rw [← E.symm.tsum_eq, ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro α
  apply ENNReal.tsum_le_tsum
  intro x
  let S := firstBulkSourceMarkedSupport
    (Finset.univ.image (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)))
    (P188.counts e.val)
  have he (i : Fin (m+1)) : firstTreePlanarOccurrence (blackVertex (e.val i).1) ∈ S := by
    have hc' : P188.counts e.val (e.val i) ≠ 0 := by
      simp only [P188.counts, Multiset.toFinsupp_apply, Multiset.count_ne_zero,
        Multiset.mem_coe, List.mem_ofFn]
      exact ⟨i,rfl⟩
    exact (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      (.inr ⟨e.val i,hc',by simp [firstBulkSourceEdgeOccurrences]⟩)
  have hroot : ((0,0) : FieldOccurrence) ∈ S := by
    have h0 : firstTreePlanarOccurrence (blackVertex (e.val 0).1) = (0,0) := by
      apply Prod.ext
      · rfl
      · exact neg_eq_zero.mp e.property
    rw [← h0]
    exact he 0
  have hd := packet8YTree_le_of_cover (n := n + (m+1)) (by omega) hs
    (Fin.append x (anchor ∘ e.val)) S (by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact ⟨initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i) j,
          (mem_firstBulkSourceMarkedSupport _ _ _).mpr
            (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))),by rw [Fin.append_left]; rfl⟩
      · exact ⟨_,he j,by rw [Fin.append_right,Function.comp_apply,anchor,neg_neg]⟩)
  have hedd : Item5Expansion.positiveWords U (List.ofFn e.val) =
      T.correctedSource (List.ofFn e.val) := by rw [List.ofFn_succ]; rfl
  rw [hedd]
  by_cases hn : n = 0
  · subst n
    have h0 := (T.routeB_correctedSource_law (e.val 0,List.ofFn (e.val ∘ Fin.succ)) 0 α x).2
      (by simp)
    have hv : T.correctedSource (List.ofFn e.val) 0 α x = 0 := by
      rw [List.ofFn_succ]
      exact h0
    rw [hv,norm_zero,zero_mul,zero_mul,zero_mul,zero_mul,ENNReal.ofReal_zero,mul_zero]
    exact bot_le
  · have hl := anchoredTreeLength_nonneg_of_mem_marked hroot
    change _ ≤ ENNReal.ofReal ((s^2)⁻¹) * (if ((0,0) : FieldOccurrence) ∈ S then
      ENNReal.ofReal (‖if n = 0 then P188.uv T e.val else T.correctedSource
        (List.ofFn e.val) n α x‖ * c.val^n / n.factorial * (r : ℝ)^(m+1) *
          Real.exp (a.val * anchoredTreeLength S)) else 0)
    rw [ite_eq_left hroot, ite_eq_right hn, ← ENNReal.ofReal_mul (pow_nonneg hρ.le _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (s ^ 2)⁻¹)]
    exact ENNReal.ofReal_le_ofReal
      (packet8YJointWeight_le_of_reserve hs hs' hb.le hρ.le (norm_nonneg _) hκ hl hc hr ha hd)

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end

