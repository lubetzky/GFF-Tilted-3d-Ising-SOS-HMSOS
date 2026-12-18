-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneUpperAddressCount
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneUpperAddressCount

/-! # The upper plane contraction on its original independently cut addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

noncomputable instance uvPlaneUpperAddressFintype (F : PhysicalT3PlaneShellCutoff) :
    Fintype (UVPlaneUpperAddress F) := by
  change Fintype (Σ c : UVPlaneUpperDatum F,
    @PhysicalT3ProductionVertex 1 c.val.val.datum.pairs c.val.val.datum.external
      c.val.val.datum.family [] (F.internal c.val.val.datum.pairs))
  exact @Sigma.instFintype _ _ (fun c => by infer_instance) (Fintype.ofFinite _)

/-- The ordered black and white internal assignments at a native upper address. -/
@[expose] noncomputable def UVPlaneUpperAddress.internal {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneUpperAddress F) : Fin 2 → JetLeg × Pt :=
  a.2.2.2.1.val ∘ Fin.cast (congrArg₂ (· + ·) a.1.property.1 a.1.property.1).symm

private noncomputable def uvPlaneUpperOrderOfDegrees {q n : ℕ} (hq : q = 1) (hn : n = 2)
    (f : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin 4) := by
  subst q n
  exact uvPlaneUnaryUpperOrder f π

/-- The native incoming order, including the permutation of the two receiving labels. -/
noncomputable def UVPlaneUpperAddress.order {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneUpperAddress F) : Equiv.Perm (Fin 4) :=
  uvPlaneUpperOrderOfDegrees a.1.property.1 a.1.property.2 a.1.val.val.datum.family a.2.2.1

private theorem UVPlaneUpperAddress.internal_mem {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneUpperAddress F) : a.internal ∈ F.internal 1 := by
  have transport (q : ℕ) (hq : q = 1) (z : ↥(F.internal q)) :
      (z.val ∘ Fin.cast (congrArg₂ (· + ·) hq hq).symm) ∈ F.internal 1 := by
    subst q
    exact z.property
  exact transport _ a.1.property.1 a.2.2.2.1

private noncomputable def uvPlaneUpperChild {F : PhysicalT3PlaneShellCutoff}
    (u : Fin 2 → JetLeg × Pt) (a : UVPlaneUpperAddress F) :
    Fin (a.1.val.val.datum.family.words 0).length → JetLeg × Pt :=
  let out (i : Fin a.1.val.val.datum.external) := u (Fin.cast a.1.property.2 i)
  physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) a.2 0

private def uvPlaneUpperPasses {F : PhysicalT3PlaneShellCutoff}
    (u : Fin 2 → JetLeg × Pt) (a : UVPlaneUpperAddress F) : Prop :=
  a.1.val.val.datum.mask 0 (Prod.fst ∘ uvPlaneUpperChild u a)

private theorem uvPlaneUpper_childOrderOfDegrees
    {q n : ℕ} (hq : q = 1) (hn : n = 2)
    {f : GaussianOccurrenceFamily (Fin 1) (q + q + n)} (hl : (f.words 0).length = 4)
    {S : Finset (Fin (q + q) → JetLeg × Pt)} (v : PhysicalT3ProductionVertex f [] S)
    (u : Fin 2 → JetLeg × Pt) :
    let z := v.2.2.1.val ∘ Fin.cast (congrArg₂ (· + ·) hq hq).symm
    let out := u ∘ Fin.cast hn
    physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) v 0 =
      Fin.append z u ∘ uvPlaneUpperOrderOfDegrees hq hn f v.2.1 ∘ Fin.cast hl := by
  subst q n
  exact uvPlaneUnaryUpperOrder_childWord hl v u

private theorem uvPlaneUpper_internal_iff {q : ℕ} (hq : q = 1)
    (x : Fin (q + q) → JetLeg × Pt) (z u : Fin 2 → JetLeg × Pt) :
    x ∘ Fin.cast (congrArg₂ (· + ·) hq hq).symm = z ↔
      x = fun i => Fin.append z u (Fin.castAdd 2 (Fin.cast (congrArg₂ (· + ·) hq hq) i)) := by
  subst q
  simp only [Function.comp_def, Fin.cast_eq_self, Fin.append_left]

private theorem perm_eq_iff_composed {ι α β : Type*} (e : ι ≃ α)
    (f g : Equiv.Perm α) (p : α → β) (hp : Function.Injective p) :
    p ∘ f ∘ e = p ∘ g ∘ e ↔ f = g := by
  constructor
  · intro h
    apply Equiv.ext
    intro i
    apply hp
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm i)
  · rintro rfl
    rfl

private theorem uvPlaneUpper_realizes_iff {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneUpperAddress F) (z u : Fin 2 → JetLeg × Pt)
    (hi : Function.Injective (Fin.append z u)) (σ : Equiv.Perm (Fin 4)) :
    a.Realizes (Fin.append z u) σ ↔
      a.internal = z ∧ uvPlaneUpperPasses u a ∧ a.order = σ := by
  unfold UVPlaneUpperAddress.Realizes
  dsimp only
  simp only [Fin.append_right]
  change (_ ∧ uvPlaneUpperPasses u a ∧ uvPlaneUpperChild u a = Fin.append z u ∘ σ ∘ _) ↔ _
  have hslot := (uvPlaneUpper_internal_iff a.1.property.1 a.2.2.2.1.val z u).symm
  let e := finCongr (uvPlaneUpperLength _ a.1.property.1 a.1.property.2)
  have hword (hz : a.internal = z) :
      (uvPlaneUpperChild u a = Fin.append z u ∘ σ ∘ e) ↔ a.order = σ := by
    have hY := uvPlaneUpper_childOrderOfDegrees a.1.property.1 a.1.property.2
      (uvPlaneUpperLength _ a.1.property.1 a.1.property.2) a.2 u
    change uvPlaneUpperChild u a = Fin.append a.internal u ∘ a.order ∘ e at hY
    rw [hY, hz]
    exact perm_eq_iff_composed e a.order σ (Fin.append z u) hi
  constructor
  · intro h
    have hz : a.internal = z := hslot.mp h.1
    exact ⟨hz, h.2.1, (hword hz).mp h.2.2⟩
  · rintro ⟨hz, hm, ho⟩
    exact ⟨hslot.mpr hz, hm, (hword hz).mpr ho⟩

private theorem uvPlaneUpper_sum_orders {F : PhysicalT3PlaneShellCutoff}
    (z u : Fin 2 → JetLeg × Pt) (hz : z ∈ F.internal 1)
    (hB : (z 0).1.1.val % 2 = 0) (hW : (z 1).1.1.val % 2 ≠ 0)
    (hi : Function.Injective (Fin.append z u))
    (row : Equiv.Perm (Fin 4) → ℂ) :
    (∑ a ∈ Finset.univ.filter (fun a : UVPlaneUpperAddress F =>
      a.internal = z ∧ uvPlaneUpperPasses u a), row a.order) =
    ∑ σ ∈ Finset.univ.filter (fun σ => (uvPlaneUpperDatum σ (Fin.append z u) hB hW).val ∈ F.self),
      row σ := by
  let full := Fin.append z u
  let keep := Finset.univ.filter (fun σ => (uvPlaneUpperDatum σ full hB hW).val ∈ F.self)
  have hkeep (σ : Equiv.Perm (Fin 4)) :
      (∃! a : UVPlaneUpperAddress F, a.Realizes full σ) ↔ σ ∈ keep := by
    rw [physicalT3_planeUpper_existsUnique_address_iff F full hi hB hW σ]
    have hZ : full ∘ Fin.castAdd 2 = z := funext (Fin.append_left z u)
    simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and, hZ, hz, and_true]
  have entry (a : UVPlaneUpperAddress F) (ha : a.Realizes full a.order) : a.order ∈ keep :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (upperAddress_readback a full hi hB hW a.order ha).symm ▸ a.1.val.property⟩
  change _ = ∑ σ ∈ keep, row σ
  refine Finset.sum_bij (fun a _ => a.order) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨hza, hma⟩ := (Finset.mem_filter.mp ha).2
    exact entry a ((uvPlaneUpper_realizes_iff a z u hi a.order).mpr ⟨hza, hma, rfl⟩)
  · intro a ha b hb hab
    obtain ⟨hza, hma⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hzb, hmb⟩ := (Finset.mem_filter.mp hb).2
    have hra := (uvPlaneUpper_realizes_iff a z u hi a.order).mpr ⟨hza, hma, rfl⟩
    have hrb := (uvPlaneUpper_realizes_iff b z u hi a.order).mpr ⟨hzb, hmb, hab.symm⟩
    exact ((hkeep a.order).mpr (entry a hra)).unique hra hrb
  · intro σ hσ
    obtain ⟨a, ha, _⟩ := (hkeep σ).mpr hσ
    obtain ⟨hza, hma, hoa⟩ := (uvPlaneUpper_realizes_iff a z u hi σ).mp ha
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hza, hma⟩, hoa⟩

private theorem uvPlaneUpper_weightOfDegrees
    {q n : ℕ} (hq : q = 1) (hn : n = 2)
    {f : GaussianOccurrenceFamily (Fin 1) (q + q + n)} (hl : (f.words 0).length = 4)
    {S : Finset (Fin (q + q) → JetLeg × Pt)} (v : PhysicalT3ProductionVertex f [] S)
    (u : Fin 2 → JetLeg × Pt) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (Fin 4 → JetLeg × Pt) → ℂ)
    (hK : ∀ full (σ : Equiv.Perm (Fin 4)), K (full ∘ σ) = (σ.sign : ℂ) * K full)
    (test : ℂ) :
    let z := v.2.2.1.val ∘ Fin.cast (congrArg₂ (· + ·) hq hq).symm
    let out := u ∘ Fin.cast hn
    let full := Fin.append z u
    let Y := physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) v 0
    (Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g v *
        K (Y ∘ Fin.cast hl.symm) * test =
        g (z 0) (z 1) * K full * test / ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ)) := by
  subst q n
  intro z out full Y
  exact physicalT3_planeUpperQuartic_testedWeight_of_alternating hl v u g K full rfl (hK full) test

/-- Sum over the original upper plane data, internal assignments and output
permutations. Each retained quartet ordering has its own weight and test.
The full sum over orders keeps the signed complement of the independent cut.
The receiving positions in `u` can include a fixed raw pin. -/
theorem uvUnaryUpper_planeOrderedReadout
    (F : PhysicalT3PlaneShellCutoff) (u : Fin 2 → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (hg : ∀ b w, g b w ≠ 0 → b.1.1.val % 2 = 0 ∧ w.1.1.val % 2 ≠ 0)
    (K : (Fin 4 → JetLeg × Pt) → ℂ)
    (hK : ∀ full (σ : Equiv.Perm (Fin 4)), K (full ∘ σ) = (σ.sign : ℂ) * K full)
    (test : (Fin 2 → JetLeg × Pt) → Equiv.Perm (Fin 4) → ℂ) :
    (∑ a : UVPlaneUpperAddress F,
      let d := a.1.val.val.datum
      let out := u ∘ Fin.cast a.1.property.2
      let Y := physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) a.2 0
      if d.mask 0 (Prod.fst ∘ Y) then
        (Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g a.2 *
          K (Y ∘ Fin.cast (uvPlaneUpperLength _ a.1.property.1 a.1.property.2).symm) *
          test a.internal a.order
      else 0) =
    ∑ z ∈ F.internal 1,
      if hB : (z 0).1.1.val % 2 = 0 then
        if hW : (z 1).1.1.val % 2 ≠ 0 then
          let retained := Finset.univ.filter
            (fun σ => (uvPlaneUpperDatum σ (Fin.append z u) hB hW).val ∈ F.self)
          let row (σ : Equiv.Perm (Fin 4)) :=
            g (z 0) (z 1) * K (Fin.append z u) * test z σ /
              ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ))
          (∑ σ, row σ) - ∑ σ ∈ Finset.univ \ retained, row σ
        else 0
      else 0 := by
  classical
  let Y := uvPlaneUpperChild (F := F) u
  let mask := uvPlaneUpperPasses (F := F) u
  let row (z : Fin 2 → JetLeg × Pt) (σ : Equiv.Perm (Fin 4)) :=
    g (z 0) (z 1) * K (Fin.append z u) * test z σ /
      ((Nat.factorial 2 : ℂ) * (Nat.factorial 4 : ℂ))
  let weight (a : UVPlaneUpperAddress F) := if mask a then row a.internal a.order else 0
  have hweight (a : UVPlaneUpperAddress F) :
      (if mask a then
        (Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g a.2 *
          K (Y a ∘ Fin.cast (uvPlaneUpperLength _ a.1.property.1 a.1.property.2).symm) *
          test a.internal a.order
      else 0) = weight a := by
    exact if_congr Iff.rfl (uvPlaneUpper_weightOfDegrees a.1.property.1 a.1.property.2
      (uvPlaneUpperLength _ a.1.property.1 a.1.property.2) a.2 u g K hK
      (test a.internal a.order)) rfl
  calc
    _ = ∑ a, weight a := Finset.sum_congr rfl fun a _ => hweight a
    _ = _ := ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := F.internal 1)
    (g := UVPlaneUpperAddress.internal) (fun a _ => a.internal_mem) weight]
  apply Finset.sum_congr rfl
  intro z hz
  have sumMasked :
      (∑ a ∈ Finset.univ.filter (fun a : UVPlaneUpperAddress F => a.internal = z), weight a) =
      ∑ a ∈ Finset.univ.filter (fun a : UVPlaneUpperAddress F => a.internal = z ∧ mask a),
        row z a.order := by
    have h := Finset.sum_filter (s := Finset.univ.filter
      (fun a : UVPlaneUpperAddress F => a.internal = z)) (p := mask) (f := fun a => row z a.order)
    rw [Finset.filter_filter] at h
    rw [h]
    exact Finset.sum_congr rfl fun a ha => by
      change (if mask a then row a.internal a.order else 0) = _
      rw [(Finset.mem_filter.mp ha).2]
  rw [sumMasked]
  by_cases hB : (z 0).1.1.val % 2 = 0
  · rw [dite_eq_left hB]
    by_cases hW : (z 1).1.1.val % 2 ≠ 0
    · rw [dite_eq_left hW]
      let full := Fin.append z u
      let keep := Finset.univ.filter (fun σ => (uvPlaneUpperDatum σ full hB hW).val ∈ F.self)
      change _ = (∑ σ, row z σ) - ∑ σ ∈ Finset.univ \ keep, row z σ
      rw [← Finset.sum_sdiff (Finset.subset_univ keep) (f := row z), add_sub_cancel_left]
      by_cases hi : Function.Injective full
      · exact uvPlaneUpper_sum_orders z u hz hB hW hi (row z)
      · obtain ⟨i, j, hij, h⟩ : ∃ i j, i ≠ j ∧ full i = full j := by
          by_contra! h
          exact hi fun x y he => by_contra fun hn => h x y hn he
        have hK₀ := physicalT3_planeUpper_alternating_eq_zero_of_collision full K (hK full) hij h
        change K (Fin.append z u) = 0 at hK₀
        simp only [row, hK₀, mul_zero, zero_mul, zero_div, Finset.sum_const_zero]
    · rw [dite_eq_right hW]
      have hzero : g (z 0) (z 1) = 0 := by
        by_contra h
        exact hW (hg _ _ h).2
      simp only [row, hzero, zero_mul, zero_div, Finset.sum_const_zero]
  · rw [dite_eq_right hB]
    have hzero : g (z 0) (z 1) = 0 := by
      by_contra h
      exact hB (hg _ _ h).1
    simp only [row, hzero, zero_mul, zero_div, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3
