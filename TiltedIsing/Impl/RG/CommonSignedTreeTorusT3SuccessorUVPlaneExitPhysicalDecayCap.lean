-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOmittedCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalConstantLegs
import Mathlib.Tactic

/-! # The plane-exit cap with decay in the pinned coordinate

In `…OmittedCap` the cap carried the factor `#Pin`, which grows with the section window.
Here the reserve exponent `c` is split in two halves. One half pays the length cut `R`; the
other half pays the distance `ℓ` of the pinned output from a fixed anchor region, so that the
pinned coordinate is summed against the decaying weight `exp (-(c/2) sqrt (s ℓ))` instead of
being counted. The constant `Λ` bounding that sum is independent of the window.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

private theorem sum_subtype_eq_sum_ite'' {T β : Type*} [Fintype T] [AddCommMonoid β]
    (P : T → Prop) [DecidablePred P] (F : T → β) :
    ∑ a : {a // P a}, F a.val = ∑ a, if P a then F a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm

/-- Pinned cover with a position-dependent constant. -/
theorem sum_le_sum_mul_of_pinned_cover
    {T : Type*} [Fintype T] {Q : Type*} (pin : Fin 4) (pos : T → Pt)
    (vOf : T → Fin 4 → Q × Pt) (hinj : Function.Injective vOf)
    (hpos : ∀ t, (vOf t pin).2 = pos t) (Pin : Finset Pt)
    (G : (Fin 4 → Q × Pt) → ℝ≥0∞) (φ : T → ℝ≥0∞) (K : Pt → ℝ≥0∞) (B : ℝ≥0∞)
    (hφ : ∀ t, φ t ≠ 0 → pos t ∈ Pin)
    (hφG : ∀ t, φ t ≤ K (pos t) * G (vOf t))
    (hres : ∀ x₀ ∈ Pin, ∑' v : {v : Fin 4 → Q × Pt // (v pin).2 = x₀}, G v.val ≤ B) :
    ∑ t, φ t ≤ ∑ x₀ ∈ Pin, K x₀ * B := by
  classical
  have hsplit (t : T) : φ t = ∑ x₀ ∈ Pin, if pos t = x₀ then φ t else 0 := by
    by_cases h0 : φ t = 0
    · simp [h0]
    · rw [Finset.sum_ite_eq]
      simp [hφ t h0]
  have hfib (x₀ : Pt) (hx : x₀ ∈ Pin) :
      (∑ t, if pos t = x₀ then φ t else 0) ≤ K x₀ * B := by
    calc
      (∑ t, if pos t = x₀ then φ t else 0) ≤ ∑ t, if pos t = x₀ then K x₀ * G (vOf t) else 0 :=
        Finset.sum_le_sum fun t _ => by
          split_ifs with h
          · exact h ▸ hφG t
          · exact le_rfl
      _ = K x₀ * ∑ t, if pos t = x₀ then G (vOf t) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp
      _ ≤ K x₀ * B := by
        refine mul_le_mul' le_rfl ?_
        have hs : (∑ t, if pos t = x₀ then G (vOf t) else 0) =
            ∑ t : {t : T // pos t = x₀}, G (vOf t.val) :=
          (sum_subtype_eq_sum_ite'' (fun t : T => pos t = x₀) (fun t => G (vOf t))).symm
        rw [hs, ← tsum_fintype (L := SummationFilter.unconditional _)]
        let f : {t : T // pos t = x₀} → {v : Fin 4 → Q × Pt // (v pin).2 = x₀} :=
          fun t => ⟨vOf t.val, (hpos t.val).trans t.property⟩
        have hf : Function.Injective f := fun a b hab =>
          Subtype.ext (hinj (congrArg Subtype.val hab))
        exact (ENNReal.tsum_comp_le_tsum_of_injective hf (fun v => G v.val)).trans (hres x₀ hx)
  calc
    ∑ t, φ t = ∑ t, ∑ x₀ ∈ Pin, if pos t = x₀ then φ t else 0 :=
      Finset.sum_congr rfl fun t _ => hsplit t
    _ = ∑ x₀ ∈ Pin, ∑ t, if pos t = x₀ then φ t else 0 := Finset.sum_comm
    _ ≤ ∑ x₀ ∈ Pin, K x₀ * B := Finset.sum_le_sum fun x₀ hx => hfib x₀ hx

/-- A row of length `l` at least `R` and at least the pinned distance `ℓ` is paid by the product of
the two half-exponent decays and the reserve weight `exp (c sqrt (s l))`. -/
theorem enorm_le_decay_mul_of_long {s c R ℓ l : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hR : R ≤ l)
    (hℓ : ℓ ≤ l) (z : ℝ≥0∞) :
    z ≤ ENNReal.ofReal (Real.exp (-(c / 2) * Real.sqrt (s * R))) *
      (ENNReal.ofReal (Real.exp (-(c / 2) * Real.sqrt (s * ℓ))) *
        (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * l))) * z)) := by
  have h1 : Real.sqrt (s * R) ≤ Real.sqrt (s * l) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR hs)
  have h2 : Real.sqrt (s * ℓ) ≤ Real.sqrt (s * l) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hℓ hs)
  have h3 : 1 ≤ Real.exp (-(c / 2) * Real.sqrt (s * R)) *
      (Real.exp (-(c / 2) * Real.sqrt (s * ℓ)) * Real.exp (c * Real.sqrt (s * l))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hc]
  calc
    z = 1 * z := (one_mul z).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(c / 2) * Real.sqrt (s * R)) *
        (Real.exp (-(c / 2) * Real.sqrt (s * ℓ)) * Real.exp (c * Real.sqrt (s * l)))) * z :=
      mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal h3) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul (Real.exp_nonneg _),
        mul_assoc, mul_assoc]

/-- The absolute coefficient mass of the independent plane exit, on its own tagged support, is
at most `W * exp (-(c/2) sqrt (s R)) * Λ * Bres / (min 1 s)^8`, with `Λ` bounding the pinned sum
`∑_{x₀ ∈ V} exp (-(c/2) sqrt (s ℓ x₀))`. Conditional on the nested windows (`hS hB hIS hIB`), on
`hlong` and `hdist` (every nonzero omitted row has length at least `R` and at least `ℓ` of its
pinned position), on the wedge bound `hW`, on `hΛ`, and on the address reserve `hres` at every pin
in the section window `V`. It proves no reserve and no length bound. -/
theorem uvPlaneTaggedSectionMaskComplement_support_coeffMass_le_of_pinDecay
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {n b d m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (hS : kept.self ⊆ full.self) (hB : kept.branch ⊆ full.branch)
    (hIS : ∀ d ∈ kept.self, kept.internal d.datum.pairs ⊆ full.internal d.datum.pairs)
    (hIB : ∀ d ∈ kept.branch, kept.internal d.2.pairs ⊆ full.internal d.2.pairs)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace b)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (orders : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) (Pν : (Option ι →₀ ℕ) → Prop)
    (childLength : UVPlaneFastRawAddress A orders b → ℝ)
    {κ s c R W Λ : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hc : 0 ≤ c) (hW0 : 0 ≤ W)
    (ℓ : Pt → ℝ) (pin : Fin 4)
    (hlong : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V)
      (h : UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b)),
      ¬ h.inWindow kept → Pν (h.multidegree (UVPlaneFastRawAddress.multidegree tag)) →
      h.weight g
        (fun (h : UVPlaneFastRawAddress A orders b) (w : SourceWord) (k : ℕ)
            (α : Fin k → JetLeg) (x : Fin k → Pt) =>
            if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0)
        (fun i => (α i, (x i).val)) (fun _ _ => 1) ≠ 0 →
      R ≤ h.length childLength)
    (hdist : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V)
      (h : UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b)),
      ¬ h.inWindow kept → Pν (h.multidegree (UVPlaneFastRawAddress.multidegree tag)) →
      h.weight g
        (fun (h : UVPlaneFastRawAddress A orders b) (w : SourceWord) (k : ℕ)
            (α : Fin k → JetLeg) (x : Fin k → Pt) =>
            if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0)
        (fun i => (α i, (x i).val)) (fun _ _ => 1) ≠ 0 →
      ℓ (x pin).val ≤ h.length childLength)
    (hW : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V), ‖uvPlaneSectionWedge ix emit I α x‖ ≤ W)
    (hΛ : ∑ x₀ ∈ V, Real.exp (-(c / 2) * Real.sqrt (s * ℓ x₀)) ≤ Λ)
    {Bres : ℝ≥0∞} (hBres : Bres ≠ ⊤)
    (hres : ∀ x₀ ∈ V, uvPlanePinnedReservedMass
        (uvOriginalPlaneQuartetRowsOfAddress full g
          (fun (h : UVPlaneFastRawAddress A orders b) (w : SourceWord) (k : ℕ)
            (α : Fin k → JetLeg) (x : Fin k → Pt) =>
            if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0))
        (fun _ _ => UVPlaneQuartetNestedAddress.length (F := full) childLength)
        κ s c pin x₀ ≤ Bres) :
    (∑ ν ∈ (uvPlaneTaggedSectionMaskComplement full kept g
        (physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J) V ix emit I).support.filter
          Pν,
      ‖(uvPlaneTaggedSectionMaskComplement full kept g
        (physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J) V ix emit I).coeff ν‖) ≤
      W * Real.exp (-(c / 2) * Real.sqrt (s * R)) * Λ * Bres.toReal / (min 1 s) ^ 8 := by
  classical
  let fastRow : UVPlaneFastRawAddress A orders b → SourceWord → (k : ℕ) → (Fin k → JetLeg) →
      (Fin k → Pt) → ℂ :=
    fun h w k α x => if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0
  let N := UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b)
  let L : N → ℝ := UVPlaneQuartetNestedAddress.length (F := full) childLength
  let wrow (α : Fin 4 → JetLeg) (x : Fin 4 → V) (h : N) : ℂ :=
    h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1)
  let Wd (α : Fin 4 → JetLeg) (x : Fin 4 → V) : ℂ := uvPlaneSectionWedge ix emit I α x
  let f (α : Fin 4 → JetLeg) (x : Fin 4 → V) (h : N) : ℝ :=
    if h.inWindow kept then 0 else
      if Pν (h.multidegree (UVPlaneFastRawAddress.multidegree tag)) then ‖Wd α x * wrow α x h‖
      else 0
  let X : ℝ := ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V, ∑ h : N, f α x h
  have hmass : (∑ ν ∈ (uvPlaneTaggedSectionMaskComplement full kept g
        (physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J) V ix emit I).support.filter
          Pν,
      ‖(uvPlaneTaggedSectionMaskComplement full kept g
        (physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J) V ix emit I).coeff ν‖) ≤
      X :=
    uvPlaneTaggedSectionMaskComplement_support_filter_coeffMass_le_omittedRows full kept g hS hB hIS
      hIB C loc lift A amp tag orders sites J V ix emit I Pν
  have hf0 (α : Fin 4 → JetLeg) (x : Fin 4 → V) (h : N) : 0 ≤ f α x h := by
    unfold f
    split_ifs
    exacts [le_rfl, norm_nonneg _, le_rfl]
  -- the carrier of the pinned cover
  let T := (Fin 4 → JetLeg) × (Fin 4 → V)
  let vOf (t : T) : Fin 4 → JetLeg × Pt := fun i => (t.1 i, (t.2 i).val)
  have hinj : Function.Injective vOf := by
    intro t t' h
    have h1 : ∀ i, t.1 i = t'.1 i := fun i => congrArg Prod.fst (congrFun h i)
    have h2 : ∀ i, (t.2 i : Pt) = (t'.2 i : Pt) := fun i => congrArg Prod.snd (congrFun h i)
    exact Prod.ext (funext h1) (funext fun i => Subtype.ext (h2 i))
  let rows := uvOriginalPlaneQuartetRowsOfAddress full g fastRow
  let G (v : Fin 4 → JetLeg × Pt) : ℝ≥0∞ :=
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v) * jetPositionWeight κ s (Prod.snd ∘ v)) *
      (rows [] 4 (Prod.fst ∘ v) (Prod.snd ∘ v)).reservedMass L s c
  have hres' : ∀ x₀ ∈ V, ∑' v : {v : Fin 4 → JetLeg × Pt // (v pin).2 = x₀}, G v.val ≤ Bres :=
    fun x₀ hx => hres x₀ hx
  let E : ℝ := Real.exp (-(c / 2) * Real.sqrt (s * R))
  let D (x₀ : Pt) : ℝ := Real.exp (-(c / 2) * Real.sqrt (s * ℓ x₀))
  let m0 : ℝ := (min 1 s) ^ 8
  have hm0 : 0 < m0 := pow_pos (lt_min one_pos hs) 8
  -- the per-row bound
  let φ (t : T) : ℝ≥0∞ := ∑ h : N, ENNReal.ofReal (f t.1 t.2 h)
  have hωrow (t : T) (h : N) :
      ENNReal.ofReal (f t.1 t.2 h) ≤ ENNReal.ofReal W * (ENNReal.ofReal E *
        (ENNReal.ofReal (D (t.2 pin).val) *
          (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) * ‖wrow t.1 t.2 h‖ₑ))) := by
    by_cases hw : h.inWindow kept
    · simp [f, hw]
    · by_cases hP : Pν (h.multidegree (UVPlaneFastRawAddress.multidegree tag))
      swap
      · simp [f, hw, hP]
      have hfe : ENNReal.ofReal (f t.1 t.2 h) = ‖Wd t.1 t.2‖ₑ * ‖wrow t.1 t.2 h‖ₑ := by
        simp only [f, hw, hP, ite_false, ite_true]
        rw [ofReal_norm, enorm_mul]
      rw [hfe]
      have h1 : ‖Wd t.1 t.2‖ₑ ≤ ENNReal.ofReal W := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hW _ _)
      by_cases hz : wrow t.1 t.2 h = 0
      · simp [hz]
      · exact mul_le_mul' h1
          (enorm_le_decay_mul_of_long hs.le hc (hlong t.1 t.2 h hw hP hz) (hdist t.1 t.2 h hw hP hz) _)
  have hrmeq (t : T) : (rows [] 4 (Prod.fst ∘ vOf t) (Prod.snd ∘ vOf t)).reservedMass L s c =
      ∑ h : N, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) * ‖wrow t.1 t.2 h‖ₑ :=
    uvOriginalPlaneQuartetRows_reservedMass_eq full g fastRow L (Prod.fst ∘ vOf t)
      (Prod.snd ∘ vOf t) s c
  let K (x₀ : Pt) : ℝ≥0∞ := ENNReal.ofReal W * ENNReal.ofReal E * ENNReal.ofReal (D x₀)
  have hφG (t : T) : ENNReal.ofReal m0 * φ t ≤ K (t.2 pin).val * G (vOf t) := by
    let S := ∑ h : N, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) * ‖wrow t.1 t.2 h‖ₑ
    have hφ1 : φ t ≤ ENNReal.ofReal W * (ENNReal.ofReal E *
        (ENNReal.ofReal (D (t.2 pin).val) * S)) := by
      calc
        φ t ≤ ∑ h : N, ENNReal.ofReal W * (ENNReal.ofReal E *
            (ENNReal.ofReal (D (t.2 pin).val) *
              (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) * ‖wrow t.1 t.2 h‖ₑ))) :=
          Finset.sum_le_sum fun h _ => hωrow t h
        _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlow : m0 ≤ s ^ jetWordOrder (Prod.fst ∘ vOf t) *
        jetPositionWeight κ s (Prod.snd ∘ vOf t) :=
      (min_pow_le_pow_jetWordOrder hs _).trans
        (le_mul_of_one_le_right (pow_nonneg hs.le _) (one_le_jetPositionWeight hκ s _))
    have hmin : ENNReal.ofReal m0 * S ≤ G (vOf t) := by
      change _ ≤ ENNReal.ofReal _ * (rows [] 4 (Prod.fst ∘ vOf t) (Prod.snd ∘ vOf t)).reservedMass L s c
      rw [hrmeq t]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hlow) le_rfl
    calc
      ENNReal.ofReal m0 * φ t ≤ ENNReal.ofReal m0 * (ENNReal.ofReal W * (ENNReal.ofReal E *
          (ENNReal.ofReal (D (t.2 pin).val) * S))) :=
        mul_le_mul' le_rfl hφ1
      _ = K (t.2 pin).val * (ENNReal.ofReal m0 * S) := by simp only [K]; ring
      _ ≤ _ := mul_le_mul' le_rfl hmin
  have hM1 := sum_le_sum_mul_of_pinned_cover (T := T) (Q := JetLeg) pin
    (fun t => (t.2 pin).val) vOf hinj (fun t => rfl) V G
    (fun t => ENNReal.ofReal m0 * φ t) K Bres (fun t _ => (t.2 pin).property) hφG hres'
  -- from ENNReal back to real numbers
  have hA : ENNReal.ofReal X = ∑ t : T, φ t := by
    show ENNReal.ofReal X = ∑ t : (Fin 4 → JetLeg) × (Fin 4 → V), φ t
    rw [Fintype.sum_prod_type]
    simp only [X]
    rw [ENNReal.ofReal_sum_of_nonneg (fun α _ => Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun h _ => hf0 α x h)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun h _ => hf0 α x h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => hf0 α x h)]
  have hsumK : (∑ x₀ ∈ V, K x₀ * Bres) ≤
      ENNReal.ofReal W * ENNReal.ofReal E * (ENNReal.ofReal Λ * Bres) := by
    have hD0 (x₀ : Pt) : 0 ≤ D x₀ := Real.exp_nonneg _
    calc
      (∑ x₀ ∈ V, K x₀ * Bres) =
          ENNReal.ofReal W * ENNReal.ofReal E *
            ((∑ x₀ ∈ V, ENNReal.ofReal (D x₀)) * Bres) := by
        simp only [K]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        ring
      _ ≤ _ := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x₀ _ => hD0 x₀)]
        exact ENNReal.ofReal_le_ofReal hΛ
  have hB1 : ENNReal.ofReal (m0 * X) ≤
      ENNReal.ofReal W * ENNReal.ofReal E * (ENNReal.ofReal Λ * Bres) := by
    rw [ENNReal.ofReal_mul hm0.le, hA, Finset.mul_sum]
    exact hM1.trans hsumK
  have hne : ENNReal.ofReal W * ENNReal.ofReal E * (ENNReal.ofReal Λ * Bres) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBres)
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne).mp hB1
  have hΛ0 : 0 ≤ Λ := le_trans (Finset.sum_nonneg fun x₀ _ => Real.exp_nonneg _) hΛ
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hW0,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hΛ0] at hreal
  have hX : X ≤ W * E * (Λ * Bres.toReal) / m0 := by
    rw [le_div_iff₀ hm0]
    linarith
  calc
    _ ≤ X := hmass
    _ ≤ W * E * (Λ * Bres.toReal) / m0 := hX
    _ = W * Real.exp (-(c / 2) * Real.sqrt (s * R)) * Λ * Bres.toReal / (min 1 s) ^ 8 := by
      simp only [E, m0]
      ring

end TiltedIsing.Impl.RG.Packet3
