-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Bilinear
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry

import TiltedIsing.Impl.RG.RenormalizedTreeCovariantKernels
import Mathlib.Tactic

/-! # Integrating a parent line into a child with only summed sources -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Shift both the labeled source word and the field positions. Fixing one
incoming field becomes pinning the first source at the origin, even for
repeated sources. -/
def item5FieldToSourcePin {n m : ℕ} (i : Fin n) (y : Pt) :
    ({x : Fin n → Pt // x i = y} × (Fin (m + 1) → CoefficientRgEdge)) ≃
      ((Fin n → Pt) × Item5PinnedSources m 0) where
  toFun u :=
    (fun k => u.1.val k - anchor (u.2 0),
      ⟨fun k => item5SourceAt (anchor (u.2 k) - anchor (u.2 0)) (u.2 k).2, by
        rw [item5SourceAt_anchor, sub_self]⟩)
  invFun u :=
    (⟨fun k => u.1 k + (y - u.1 i), by abel⟩,
      fun k => item5SourceAt (anchor (u.2.val k) + (y - u.1 i)) (u.2.val k).2)
  left_inv u := by
    have h : y - (u.1.val i - anchor (u.2 0)) = anchor (u.2 0) := by
      rw [u.1.property]
      abel
    apply Prod.ext
    · apply Subtype.ext
      funext k
      exact (congrArg (u.1.val k - anchor (u.2 0) + ·) h).trans (sub_add_cancel _ _)
    · funext k
      change item5SourceAt (anchor (item5SourceAt
        (anchor (u.2 k) - anchor (u.2 0)) (u.2 k).2) + (y - (u.1.val i - anchor (u.2 0))))
        (u.2 k).2 = u.2 k
      rw [h, item5SourceAt_anchor, sub_add_cancel, item5SourceAt_reconstruct]
  right_inv u := by
    have h : anchor (item5SourceAt (anchor (u.2.val 0) + (y - u.1 i)) (u.2.val 0).2) =
        y - u.1 i := by rw [item5SourceAt_anchor, u.2.property, zero_add]
    apply Prod.ext
    · funext k
      change u.1 k + (y - u.1 i) - _ = u.1 k
      rw [h, add_sub_cancel_right]
    · apply Subtype.ext
      funext k
      change item5SourceAt (anchor (item5SourceAt (anchor (u.2.val k) + (y - u.1 i))
        (u.2.val k).2) - _) (u.2.val k).2 = u.2.val k
      rw [h, item5SourceAt_anchor, add_sub_cancel_right, item5SourceAt_reconstruct]

/-- The exchange of sums for a child all of whose sources are summed.
The cutoff may select any subset dominated by the complete source-pinned
envelope after reindexing. This inequality uses a whole integrated line and
allows zero line mass or zero child activity. -/
theorem item5_integratedLine_le_of_sourceEnvelope {n m : ℕ} (i : Fin n)
    (G : Pt → ENNReal)
    (A : (Fin (m + 1) → CoefficientRgEdge) → (Fin n → Pt) → ENNReal)
    (B : Item5PinnedSources m 0 → (Fin n → Pt) → ENNReal)
    (h : ∀ (y : Pt) (u : {x : Fin n → Pt // x i = y} ×
        (Fin (m + 1) → CoefficientRgEdge)),
      let v := item5FieldToSourcePin i y u
      A u.2 u.1.val ≤ B v.2 v.1) :
    (∑' e : Fin (m + 1) → CoefficientRgEdge, ∑' x : Fin n → Pt, G (x i) * A e x) ≤
      (∑' y, G y) * ∑' e : Item5PinnedSources m 0, ∑' x : Fin n → Pt, B e x := by
  let E := Equiv.sigmaFiberEquiv (fun x : Fin n → Pt => x i)
  have hg : ∀ y : Pt,
      (∑' e : Fin (m + 1) → CoefficientRgEdge, ∑' x : {x : Fin n → Pt // x i = y},
        A e x.val) ≤ ∑' e : Item5PinnedSources m 0, ∑' x : Fin n → Pt, B e x := by
    intro y
    rw [ENNReal.tsum_comm,
      ← ENNReal.tsum_prod (f := fun x : {x : Fin n → Pt // x i = y} => fun e => A e x.val)]
    refine (ENNReal.tsum_le_tsum (h y)).trans_eq ?_
    exact ((item5FieldToSourcePin (m := m) i y).tsum_eq (fun v => B v.2 v.1)).trans
      ((ENNReal.tsum_prod (f := fun x e => B e x)).trans ENNReal.tsum_comm)
  rw [ENNReal.tsum_comm]
  calc
    _ = ∑' u : Σ y : Pt, {x : Fin n → Pt // x i = y},
        ∑' e : Fin (m + 1) → CoefficientRgEdge, G u.1 * A e u.2.val := by
      rw [← E.tsum_eq]
      refine tsum_congr fun u => ?_
      rw [show (E u) i = u.1 from u.2.property]
      rfl
    _ = ∑' y : Pt, G y * ∑' e : Fin (m + 1) → CoefficientRgEdge,
        ∑' x : {x : Fin n → Pt // x i = y}, A e x.val := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun y => ?_
      simp only [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_comm
    _ ≤ ∑' y, G y * (∑' e : Item5PinnedSources m 0, ∑' x : Fin n → Pt, B e x) :=
      ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (hg y)
    _ = _ := ENNReal.tsum_mul_right

/-- Implement the domination hypothesis of the exchange for the actual
positive endpoint, using its declared character and the joined weight.
The character drops after taking the absolute value. -/
theorem item5_endpoint_joinedAtom_translate_of_sourceTranslation {p} {U : PosWord → Raw}
    (hU : SourceTranslation p U) {n m : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (e : Fin (m + 1) → CoefficientRgEdge)
    (t : Pt) (κ s : ℝ) :
    let f : Fin (m + 1) → CoefficientRgEdge := fun k => item5SourceAt (anchor (e k) + t) (e k).2
    let y : Fin n → Pt := fun k => x k + t
    ‖Item5Expansion.positiveWords U (List.ofFn f) n a y‖ₑ *
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s
          (Fin.append y (anchor ∘ f))))) =
      ‖Item5Expansion.positiveWords U (List.ofFn e) n a x‖ₑ *
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s
          (Fin.append x (anchor ∘ e))))) := by
  intro f y
  have hf (k : Fin (m + 1)) : (f k).2 = (e k).2 ∧ anchor (f k) = anchor (e k) + t :=
    ⟨rfl, item5SourceAt_anchor _ _⟩
  have hn : U (f 0, List.ofFn (fun i => f i.succ)) n a y =
      U (e 0, List.ofFn (fun i => e i.succ)) n a x *
        renormalizedLatticeCharacter (jetWordMomentum p a) t := hU m e f t hf n a x
  have hx : Fin.append y (anchor ∘ f) = fun k => Fin.append x (anchor ∘ e) k + t := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, y]
    · simp only [Fin.append_right, Function.comp_apply, (hf j).2]
  simp only [List.ofFn_succ, Item5Expansion.positiveWords, hn, ← ofReal_norm, norm_mul,
    renormalizedLatticeCharacter_norm, mul_one, hx, wickSpatialLength_sites_translate]

/-- With the actual covariant endpoint and its joined weight the
exchanged bound uses the very same endpoint pinned at source zero. -/
theorem item5_integratedLine_endpoint_le_of_sourceTranslation {p} {U : PosWord → Raw}
    (hU : SourceTranslation p U) {n m : ℕ} (i : Fin n) (a : Fin n → JetLeg)
    (κ s : ℝ) (G : Pt → ENNReal) :
    let mass (e : Fin (m + 1) → CoefficientRgEdge) (x : Fin n → Pt) :=
      ‖Item5Expansion.positiveWords U (List.ofFn e) n a x‖ₑ *
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s
          (Fin.append x (anchor ∘ e)))))
    (∑' e : Fin (m + 1) → CoefficientRgEdge, ∑' x : Fin n → Pt, G (x i) * mass e x) ≤
      (∑' y, G y) * ∑' e : Item5PinnedSources m 0, ∑' x : Fin n → Pt, mass e.val x := by
  intro mass
  apply item5_integratedLine_le_of_sourceEnvelope i G mass (fun e => mass e.val)
  intro y u v
  have h := item5_endpoint_joinedAtom_translate_of_sourceTranslation hU a u.1.val u.2
    (-anchor (u.2 0)) κ s
  have he : v.2.val = fun k => item5SourceAt (anchor (u.2 k) + -anchor (u.2 0)) (u.2 k).2 := by
    funext k
    change item5SourceAt (anchor (u.2 k) - anchor (u.2 0)) (u.2 k).2 = _
    rw [sub_eq_add_neg]
  have hx : v.1 = fun k => u.1.val k + -anchor (u.2 0) := by
    funext k
    change u.1.val k - anchor (u.2 0) = _
    rw [sub_eq_add_neg]
  change mass u.2 u.1.val ≤ mass v.2.val v.1
  rw [he, hx]
  exact h.symm.le

/-- The endpoint change keeps its source translation character after
subtraction. The exchange therefore applies to an initial mark whose
activity is measured in the source-pinned endpoint mass. -/
theorem item5_sourceTranslation_sub {p} {U V : PosWord → Raw}
    (hU : SourceTranslation p U) (hV : SourceTranslation p V) :
    SourceTranslation p (fun e n l x => V e n l x - U e n l x) := by
  intro m e f t h n a x
  dsimp only
  rw [hU m e f t h n a x, hV m e f t h n a x, sub_mul]

private def pinnedSingletonDirections : Fin 3 ≃ Item5PinnedSources 0 0 where
  toFun d := ⟨fun _ => item5SourceAt 0 d, item5SourceAt_anchor _ _⟩
  invFun e := (e.val 0).2
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    change item5SourceAt 0 (e.val 0).2 = e.val 0
    exact (congrArg (fun x => item5SourceAt x (e.val 0).2) e.property.symm).trans
      (item5SourceAt_reconstruct _)

/-- In the first split allocation, integrating a line into the fresh local
singleton costs the line's full integrated norm and three edge directions.
The local coefficients can vary with their edge. The bound applies to the
fresh mark with the cap on the changed coefficient as well. -/
theorem item5_integratedLine_sourceLocal_le_of_activity
    (i : Fin 2) (G : Pt → ENNReal)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (C : ℝ) (v w : Fin 2)
    (hΓ : ∀ e, ‖Γ e v w‖ ≤ C) :
    let l : Fin 2 → JetLeg :=
      fun k => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) k, JetMultiIndex.zero)
    (∑' e : Fin 1 → CoefficientRgEdge, ∑' x : Fin 2 → Pt,
        G (x i) * ‖sourceLocal (e 0) (Γ (e 0)) 2 l x‖ₑ) ≤
      (∑' y, G y) * (3 * ENNReal.ofReal C) := by
  classical
  intro l
  let B (_ : Item5PinnedSources 0 0) (x : Fin 2 → Pt) : ENNReal :=
    if x = 0 then ENNReal.ofReal C else 0
  have h := item5_integratedLine_le_of_sourceEnvelope i G
    (fun e x => ‖sourceLocal (e 0) (Γ (e 0)) 2 l x‖ₑ) B (by
      intro y u v'
      let e := u.2 0
      by_cases hx : u.1.val = fun _ => anchor e
      · have hz : v'.1 = 0 := by
          funext k
          change u.1.val k - anchor e = 0
          rw [congrFun hx k, sub_self]
        have he : sourceLocal e (Γ e) 2 l u.1.val = Γ e v w := by
          rw [hx]
          simpa only [l, Pi.zero_apply, zero_add, ite_true] using
            item5_sourceLocal_coefficient e (Γ e) v w 0
        change ‖sourceLocal e (Γ e) 2 l u.1.val‖ₑ ≤ B v'.2 v'.1
        rw [he]
        simp only [B, hz, ite_true, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hΓ e)
      · rw [item5_sourceLocal_eq_zero_of_unsupported e (Γ e) l u.1.val
            (fun h => hx h.2), enorm_zero]
        exact zero_le)
  refine h.trans_eq ?_
  congr 1
  rw [← pinnedSingletonDirections.tsum_eq]
  have hB (e : Item5PinnedSources 0 0) : (∑' x, B e x) = ENNReal.ofReal C := by
    rw [tsum_eq_single 0]
    · simp [B]
    · intro x hx
      simp [B, hx]
  simp only [hB, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- At the two-bilinear split the outgoing engineering factor is `s / 2`.
With the incoming on-site singleton and one integrated zero-jet line the
resulting scale power is zero. Here `G` includes the line's spatial weight. -/
theorem item5_integratedLine_sourceLocal_outgoing_le_of_activity
    (i : Fin 2) (G : Pt → ENNReal)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (C : ℝ) (v w : Fin 2)
    (hΓ : ∀ e, ‖Γ e v w‖ ≤ C)
    {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hG : (∑' y, G y) ≤ ENNReal.ofReal (c / s)) :
    let l : Fin 2 → JetLeg :=
      fun k => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) k, JetMultiIndex.zero)
    ENNReal.ofReal (s / 2) *
        (∑' e : Fin 1 → CoefficientRgEdge, ∑' x : Fin 2 → Pt,
          G (x i) * ‖sourceLocal (e 0) (Γ (e 0)) 2 l x‖ₑ) ≤
      ENNReal.ofReal (3 / 2 * c * C) := by
  intro l
  have h := item5_integratedLine_sourceLocal_le_of_activity i G Γ C v w hΓ
  refine (mul_le_mul' le_rfl (h.trans (mul_le_mul' hG le_rfl))).trans_eq ?_
  rw [show (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
    ← ENNReal.ofReal_mul (div_nonneg hc hs.le),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ s / 2)]
  congr 1
  field_simp

end TiltedIsing.Impl.RG.Packet3
