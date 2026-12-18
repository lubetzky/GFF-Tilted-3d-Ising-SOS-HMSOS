-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAnchor

/-! # The anchored absolute mark bound (`hmark`) at the interface objects

The proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] (proof of `prop:interface-perturbed-absolute-history`) and eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`].

For a compatible family `𝒳` of gas components with enlarged footprints in a finite set `W` of reference faces, the
sum of the absolute weights of all marks with footprint in `W` and required components in `𝒳` is at most
`δ_t (5 |W| + ∑_{B ∈ 𝒳} E_B)`, where `δ_t = ‖U‖ e^{-c t}` and `t ≥ max (t_0, 4 C_0 log 3)`.

* reference marks (`interfaceRefMarkSum_le`): the marks of one label sum to `|a_t(X)|`, the label is anchored at a
  reference plaquette whose face lies in `W` (`interfaceRefCarrier_face_mem_markFaces`), at most `|W|` anchors;
* interaction marks (`interfaceIntMarkSum_le`): the localized Mobius budget `3^{C_0 m_X}` of
  `interfaceCompMobius_absSum_le`, supported on labels whose carrier meets a plane changed by `𝒳`, anchored at
  the `|D| ≤ 4|W| + ∑ E_B` changed planes (`interfaceCompChange_card_le`).

(The source has `3 δ_t |W|`: the constant `5` is the absolute constant of the Lean change count
`interfaceGroupContactChange'_card_le`, which counts `2` triangles per face twice.)
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

/-- The sum of a function over `α ⊕ β` in `ℝ≥0∞`. -/
theorem tsum_sum_ennreal {α β : Type} (f : α ⊕ β → ℝ≥0∞) :
    ∑' o, f o = ∑' a, f (Sum.inl a) + ∑' b, f (Sum.inr b) := by
  rw [← (Equiv.sumEquivSigmaBool α β).symm.tsum_eq, ENNReal.tsum_sigma', tsum_bool]
  rfl

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The reference marks of one label sum to at most `|a_t(X)|`, and only if the label has a reference plaquette
and its footprint lies in `W`. -/
theorem interfaceRefMarkSum_le (t : ℝ) (Wf : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (x : InterfaceContactLabelOf U hn M) :
    ∑' _r : InterfaceGasRefMark U hn M x,
        ENNReal.ofReal (if (∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) then
          |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x| /
            ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).card : ℝ)
          else 0) ≤
      if ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).Nonempty ∧
          ∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) then
        ENNReal.ofReal |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x| else 0 := by
  classical
  generalize hR : interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x = R
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
  by_cases hf : ∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf
  · by_cases hne : R.Nonempty
    · rw [if_pos hf, if_pos ⟨hne, hf⟩, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hne.card_pos
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      field_simp
      rw [← hR]
      ring
    · have : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [this]
      simp
  · rw [if_neg hf]
    simp

/-- The interaction marks of one label sum to at most `|a_t(X)| 3^{C_0 m_X}` if the carrier of `X` meets a plane
changed by a component of `𝒳`, and to `0` otherwise. -/
theorem interfaceIntMarkSum_le (β t : ℝ) (Wf : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (𝒳 : Finset (InterfaceGasComp M)) (h𝒳 : InterfaceGasCompatible M 𝒳)
    (x : InterfaceContactLabelOf U hn M) :
    ∑' v : InterfaceGasIntMark U hn M β x,
        ENNReal.ofReal (if ((∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) ∧ v.1 ⊆ 𝒳) then
          |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x| *
            |(interfaceCompMobius U hn M x v.1 : ℝ)| else 0) ≤
      ENNReal.ofReal |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x| *
        ((if ∃ B ∈ 𝒳, ¬ Disjoint (interfaceCompChange U hn M B)
            (U.family.carrier (interfacePhysicalContactWorld U hn M.1) x)
          then 3 ^ (C₀ * interfaceContactLabelMass U hn M x) else 0 : ℕ) : ℝ≥0∞) := by
  classical
  set a := |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x| with ha
  let g : Finset (InterfaceGasComp M) → ℝ≥0∞ := fun V =>
    if V ∈ 𝒳.powerset.erase ∅ then ENNReal.ofReal (a * (Int.natAbs (interfaceCompMobius U hn M x V) : ℝ))
    else 0
  have h1 : ∀ v : InterfaceGasIntMark U hn M β x,
      ENNReal.ofReal (if ((∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) ∧ v.1 ⊆ 𝒳) then
          a * |(interfaceCompMobius U hn M x v.1 : ℝ)| else 0) ≤ g v.1 := by
    intro v
    by_cases hc : ((∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) ∧ v.1 ⊆ 𝒳)
    · rw [if_pos hc]
      have hmem : v.1 ∈ 𝒳.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨v.2.1.ne_empty, Finset.mem_powerset.mpr hc.2⟩
      simp only [g, if_pos hmem]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    · rw [if_neg hc]; simp
  have h2 : ∑' v : InterfaceGasIntMark U hn M β x, g v.1 ≤ ∑' V : Finset (InterfaceGasComp M), g V :=
    ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective g
  have h3 : ∑' V : Finset (InterfaceGasComp M), g V =
      ∑ V ∈ 𝒳.powerset.erase ∅, ENNReal.ofReal (a * (Int.natAbs (interfaceCompMobius U hn M x V) : ℝ)) := by
    rw [tsum_eq_sum (s := 𝒳.powerset.erase ∅)]
    · refine Finset.sum_congr rfl fun V hV => ?_
      simp only [g, if_pos hV]
    · intro V hV
      simp only [g, if_neg hV]
  have h4 : (∑ V ∈ 𝒳.powerset.erase ∅,
        ENNReal.ofReal (a * (Int.natAbs (interfaceCompMobius U hn M x V) : ℝ))) =
      ENNReal.ofReal a * ((∑ V ∈ 𝒳.powerset.erase ∅,
        Int.natAbs (interfaceCompMobius U hn M x V) : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_natCast]
  calc _ ≤ ∑' v : InterfaceGasIntMark U hn M β x, g v.1 := ENNReal.tsum_le_tsum h1
    _ ≤ ∑' V : Finset (InterfaceGasComp M), g V := h2
    _ = _ := h3
    _ = _ := h4
    _ ≤ _ := by
      gcongr
      exact Nat.cast_le.mpr (interfaceCompMobius_absSum_le U hn M 𝒳 h𝒳 x)

/-- **The marks of one label** (reference and interaction), for a compatible family `𝒳` with footprints in `Wf`:
bounded by the anchored weight of the label if its carrier meets a reference plaquette whose face lies in `Wf`,
plus the anchored weight of the label if its carrier meets a plane changed by `𝒳`. -/
theorem interfaceMarkLabelSum_le (β t : ℝ) (ht : 4 * (C₀ : ℝ) * Real.log 3 ≤ t) (ht0 : 0 ≤ t)
    (Wf : Finset (InterfaceFaceOf n Θ₁ Θ₂)) (𝒳 : Finset (InterfaceGasComp M))
    (h𝒳 : InterfaceGasCompatible M 𝒳) (x : InterfaceContactLabelOf U hn M) :
    ∑' mk : (interfaceMarkedGasData U hn M β t).Mk x,
        ENNReal.ofReal (if (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳 ⟨x, mk⟩
          then |(interfaceMarkedGasData U hn M β t).mw x mk| else 0) ≤
      (if ∃ p ∈ Wf.image (fun q => interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1),
          p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x then
        ENNReal.ofReal |U.family.coefficient (interfacePhysicalContactWorld U hn M.1) x| *
          ENNReal.ofReal (Real.exp (-(3 * t * (interfaceContactLabelMass U hn M x : ℝ) / 4))) else 0) +
      (if ∃ p ∈ 𝒳.biUnion (interfaceCompChange U hn M),
          p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x then
        ENNReal.ofReal |U.family.coefficient (interfacePhysicalContactWorld U hn M.1) x| *
          ENNReal.ofReal (Real.exp (-(3 * t * (interfaceContactLabelMass U hn M x : ℝ) / 4))) else 0) := by
  classical
  have hsplit := tsum_sum_ennreal (α := InterfaceGasRefMark U hn M x)
    (β := InterfaceGasIntMark U hn M β x)
    (fun o => ENNReal.ofReal (if (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳 ⟨x, o⟩
      then |(interfaceMarkedGasData U hn M β t).mw x o| else 0))
  refine (le_of_eq hsplit).trans (add_le_add ?_ ?_)
  · -- reference marks
    have hterm : ∀ r : InterfaceGasRefMark U hn M x,
        ENNReal.ofReal (if (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳
            ⟨x, Sum.inl r⟩ then |(interfaceMarkedGasData U hn M β t).mw x (Sum.inl r)| else 0) =
          ENNReal.ofReal (if (∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) then
            |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x| /
              ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).card : ℝ)
            else 0) := by
      intro r
      have hiff : (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳 ⟨x, Sum.inl r⟩ ↔
          ∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf := by
        constructor
        · intro h f hf
          exact h.1 f hf
        · intro h
          exact ⟨fun f hf => h f hf, fun B hB => absurd hB (Finset.notMem_empty B)⟩
      by_cases hc : ∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf
      · rw [if_pos (hiff.mpr hc), if_pos hc]
        congr 1
        show |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x /
          ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).card : ℝ)| = _
        rw [abs_div, Nat.abs_cast]
      · rw [if_neg (mt hiff.mp hc), if_neg hc]
    refine le_trans (le_of_eq (tsum_congr hterm)) ((interfaceRefMarkSum_le U hn M t Wf x).trans ?_)
    by_cases hc : ((interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).Nonempty ∧
        ∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf)
    · rw [if_pos hc]
      obtain ⟨⟨p0, hp0⟩, hf⟩ := hc
      obtain ⟨q, hq, hqp⟩ := interfaceRefCarrier_face_mem_markFaces U hn M x p0 hp0
      have hex : ∃ p ∈ Wf.image (fun q => interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1),
          p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x :=
        ⟨p0, Finset.mem_image.mpr ⟨q, hf q hq, hqp⟩, (Finset.mem_inter.mp hp0).2⟩
      rw [if_pos hex, ← ENNReal.ofReal_mul (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (interface_activity_le U.family t ht0 _ x)
    · rw [if_neg hc]; exact bot_le
  · -- interaction marks
    have hterm : ∀ v : InterfaceGasIntMark U hn M β x,
        ENNReal.ofReal (if (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳
            ⟨x, Sum.inr v⟩ then |(interfaceMarkedGasData U hn M β t).mw x (Sum.inr v)| else 0) =
          ENNReal.ofReal (if ((∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) ∧ v.1 ⊆ 𝒳) then
            |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x| *
              |(interfaceCompMobius U hn M x v.1 : ℝ)| else 0) := by
      intro v
      have hiff : (interfaceMarkedGasData U hn M β t).MarksIn (fun q => q ∈ Wf) 𝒳 ⟨x, Sum.inr v⟩ ↔
          ((∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) ∧ v.1 ⊆ 𝒳) := by
        constructor
        · intro h
          exact ⟨fun f hf => h.1 f hf, fun B hB => h.2 B hB⟩
        · intro h
          exact ⟨fun f hf => h.1 f hf, fun B hB => h.2 hB⟩
      by_cases hc : ((∀ f ∈ interfaceMarkFaces U hn M x, f ∈ Wf) ∧ v.1 ⊆ 𝒳)
      · rw [if_pos (hiff.mpr hc), if_pos hc]
        congr 1
        show |contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x *
          (interfaceCompMobius U hn M x v.1 : ℝ)| = _
        rw [abs_mul]
      · rw [if_neg (mt hiff.mp hc), if_neg hc]
    refine le_trans (le_of_eq (tsum_congr hterm))
      ((interfaceIntMarkSum_le U hn M β t Wf 𝒳 h𝒳 x).trans ?_)
    by_cases hex : ∃ B ∈ 𝒳, ¬ Disjoint (interfaceCompChange U hn M B)
        (U.family.carrier (interfacePhysicalContactWorld U hn M.1) x)
    · rw [if_pos hex]
      obtain ⟨B, hB, hnd⟩ := hex
      obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.mp hnd
      have hex' : ∃ p ∈ 𝒳.biUnion (interfaceCompChange U hn M),
          p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M.1) x :=
        ⟨p, Finset.mem_biUnion.mpr ⟨B, hB, hp1⟩, hp2⟩
      rw [if_pos hex', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm : (0 : ℝ) ≤ (interfaceContactLabelMass U hn M x : ℝ) := Nat.cast_nonneg _
      have hlog : (C₀ : ℝ) * Real.log 3 ≤ t / 4 := by linarith
      have hk : ((C₀ * interfaceContactLabelMass U hn M x : ℕ) : ℝ) * Real.log 3 ≤
          t * (interfaceContactLabelMass U hn M x : ℝ) / 4 := by
        push_cast
        nlinarith [mul_nonneg hm (sub_nonneg.mpr hlog)]
      have := interface_activity_mul_pow_le U.family t (interfacePhysicalContactWorld U hn M.1) x
        (C₀ * interfaceContactLabelMass U hn M x) hk
      push_cast
      exact this
    · rw [if_neg hex]
      simp

end

end TiltedIsing.Impl.Interface
