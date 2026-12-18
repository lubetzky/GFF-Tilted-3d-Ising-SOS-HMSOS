-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Sorting

/-!
# Periodic sorting

The slab hypothesis is the correction recorded to the proof of Proposition 2.2 [`prop:sorting`]. It also supplies the intermediate ends required.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

private theorem ends_of_real_bounds (ω : ℤ → Bool) (a b : ℝ)
    (ha : ∀ z : ℤ, (z : ℝ) < a → ω z = true)
    (hb : ∀ z : ℤ, b < (z : ℝ) → ω z = false) : HasEnds ω := by
  refine ⟨⟨⌈a⌉, ?_⟩, ⟨⌊b⌋ + 1, ?_⟩⟩
  · intro z hz
    exact ha z (Int.lt_ceil.mp hz)
  · intro z hz
    apply hb z
    exact Int.floor_lt.mp (by omega)

private theorem sorted_real_bounds (ω : ℤ → Bool) (a b : ℝ)
    (ha : ∀ z : ℤ, (z : ℝ) < a → ω z = true)
    (hb : ∀ z : ℤ, b < (z : ℝ) → ω z = false) :
    (∀ z : ℤ, (z : ℝ) < a → sorted ω z = true) ∧
      (∀ z : ℤ, b < (z : ℝ) → sorted ω z = false) := by
  have he := ends_of_real_bounds ω a b ha hb
  have hstep (k : ℤ) : HasEnds (fun z : ℤ => decide (z < k)) := by
    exact ⟨⟨k, by intro z hz; simp [hz]⟩,
      ⟨k, by intro z hz; simp [not_lt.mpr hz]⟩⟩
  have hlo : ⌈a⌉ ≤ charge ω := by
    have h := charge_mono (fun z : ℤ => decide (z < ⌈a⌉)) ω (hstep _) he (by
      intro z
      by_cases hz : z < ⌈a⌉
      · simp [hz, ha z (Int.lt_ceil.mp hz)]
      · simp [hz])
    rw [charge_graphColumn] at h
    exact h
  have hhi : charge ω ≤ ⌊b⌋ + 1 := by
    have h := charge_mono ω (fun z : ℤ => decide (z < ⌊b⌋ + 1)) he (hstep _) (by
      intro z
      by_cases hz : z < ⌊b⌋ + 1
      · simp [hz]
      · have hf := hb z (Int.floor_lt.mp (by omega))
        simp [hf])
    rw [charge_graphColumn] at h
    exact h
  constructor
  · intro z hz
    have hz' := Int.lt_ceil.mpr hz
    simp [sorted, lt_of_lt_of_le hz' hlo]
  · intro z hz
    have hz' := Int.floor_lt.mpr hz
    simp [sorted, show ¬ z < charge ω by omega]

/-- Center height above the tilted reference plane (the proof of Proposition 2.2 [`prop:sorting`]). -/
noncomputable def tiltedHeight (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    ((Θ₁ : ℕ) * ((c.1 : ℝ) + 1 / 2) +
      (Θ₂ : ℕ) * ((c.2.1 : ℝ) + 1 / 2)) / (n : ℕ)

private noncomputable def fiberSlope (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) : ℝ :=
  ![((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ), 1] i

private theorem fiberSlope_pos (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    0 < fiberSlope n Θ₁ Θ₂ i := by
  have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
  have h₁ : (0 : ℝ) < (Θ₁ : ℕ) := Nat.cast_pos.mpr Θ₁.pos
  have h₂ : (0 : ℝ) < (Θ₂ : ℕ) := Nat.cast_pos.mpr Θ₂.pos
  fin_cases i <;> simp [fiberSlope, hn, h₁, h₂]

private theorem tiltedHeight_fiber (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (c : ℤ × ℤ × ℤ) (z : ℤ) :
    tiltedHeight n Θ₁ Θ₂ (setCubeCoord c i z) =
      fiberSlope n Θ₁ Θ₂ i * (z : ℝ) +
        tiltedHeight n Θ₁ Θ₂ (setCubeCoord c i 0) := by
  fin_cases i <;> simp [tiltedHeight, fiberSlope, setCubeCoord] <;> ring

private theorem slab_fiber_bounds (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (i : Fin 3) (c : ℤ × ℤ × ℤ) :
    (∀ z : ℤ, (z : ℝ) < (-(M : ℝ) - tiltedHeight n Θ₁ Θ₂ (setCubeCoord c i 0)) /
        fiberSlope n Θ₁ Θ₂ i → fiber i σ c z = true) ∧
    (∀ z : ℤ, ((M : ℝ) - tiltedHeight n Θ₁ Θ₂ (setCubeCoord c i 0)) /
        fiberSlope n Θ₁ Θ₂ i < (z : ℝ) → fiber i σ c z = false) := by
  have hs := fiberSlope_pos n Θ₁ Θ₂ i
  constructor
  · intro z hz
    apply hσ.2.1 (setCubeCoord c i z)
    have ht := (lt_div_iff₀ hs).mp hz
    have hh := tiltedHeight_fiber n Θ₁ Θ₂ i c z
    unfold tiltedHeight at hh
    unfold TiltedIsing.InBottomSlab
    unfold tiltedHeight at *
    nlinarith
  · intro z hz
    apply hσ.2.2 (setCubeCoord c i z)
    have ht := (div_lt_iff₀ hs).mp hz
    have hh := tiltedHeight_fiber n Θ₁ Θ₂ i c z
    unfold tiltedHeight at hh
    unfold TiltedIsing.InTopSlab
    unfold tiltedHeight at *
    nlinarith

/-- All coordinate fibers have prescribed ends under the tilted slabs
(the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem hasFiberEnds_of_tiltedConfigs (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (i : Fin 3) : HasFiberEnds i σ := by
  intro c
  obtain ⟨ha, hb⟩ := slab_fiber_bounds n Θ₁ Θ₂ M σ hσ i c
  exact ends_of_real_bounds _ _ _ ha hb

/-- Sorting preserves the original slab cutoff (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_preserves_slabs (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (i : Fin 3) :
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c → tetris i σ c = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c → tetris i σ c = false) := by
  have hs := fiberSlope_pos n Θ₁ Θ₂ i
  have hc (c : ℤ × ℤ × ℤ) : setCubeCoord c i (cubeCoord c i) = c := by
    fin_cases i <;> rfl
  constructor
  · intro c h
    obtain ⟨ha, hb⟩ := slab_fiber_bounds n Θ₁ Θ₂ M σ hσ i c
    apply (sorted_real_bounds _ _ _ ha hb).1 (cubeCoord c i)
    apply (lt_div_iff₀ hs).mpr
    have hh := tiltedHeight_fiber n Θ₁ Θ₂ i c (cubeCoord c i)
    rw [hc] at hh
    unfold TiltedIsing.InBottomSlab at h
    unfold tiltedHeight at hh
    unfold tiltedHeight at *
    nlinarith
  · intro c h
    obtain ⟨ha, hb⟩ := slab_fiber_bounds n Θ₁ Θ₂ M σ hσ i c
    apply (sorted_real_bounds _ _ _ ha hb).2 (cubeCoord c i)
    apply (div_lt_iff₀ hs).mpr
    have hh := tiltedHeight_fiber n Θ₁ Θ₂ i c (cubeCoord c i)
    rw [hc] at hh
    unfold TiltedIsing.InTopSlab at h
    unfold tiltedHeight at hh
    unfold tiltedHeight at *
    nlinarith

private theorem charge_from_lower_cut (ω : ℤ → Bool) (hω : HasEnds ω)
    (L : ℤ) (hL₀ : L ≤ 0) (hL : ∀ z < L, ω z = true) :
    charge ω = ({z : ℤ | L ≤ z ∧ ω z = true}.ncard : ℤ) + L := by
  classical
  let p : Set ℤ := {z | 0 ≤ z ∧ ω z = true}
  let q : Set ℤ := {z | L ≤ z ∧ z < 0 ∧ ω z = true}
  let r : Set ℤ := {z | z < 0 ∧ ω z = false}
  obtain ⟨R, hR⟩ := hω.2
  have hp : p.Finite := (Set.finite_Ico 0 R).subset (by
    intro z hz
    exact ⟨hz.1, by by_contra hn; have hf := hR z (by omega); simp_all [p]⟩)
  have hq : q.Finite := (Set.finite_Ico L 0).subset (by intro z hz; exact ⟨hz.1, hz.2.1⟩)
  have hr : r.Finite := (Set.finite_Ico L 0).subset (by
    intro z hz
    exact ⟨by by_contra hn; have ht := hL z (by omega); simp_all [r], hz.1⟩)
  have hu : {z : ℤ | L ≤ z ∧ ω z = true} = p ∪ q := by
    ext z
    simp only [p, q, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hw⟩
      by_cases hz₀ : 0 ≤ z
      · exact Or.inl ⟨hz₀, hw⟩
      · exact Or.inr ⟨hz, by omega, hw⟩
    · rintro (⟨hz, hw⟩ | ⟨hz, _, hw⟩)
      · exact ⟨le_trans hL₀ hz, hw⟩
      · exact ⟨hz, hw⟩
  have hi : Set.Ico L 0 = q ∪ r := by
    ext z
    simp only [q, r, Set.mem_union, Set.mem_Ico, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzL, hz₀⟩
      cases hw : ω z
      · exact Or.inr ⟨hz₀, rfl⟩
      · exact Or.inl ⟨hzL, hz₀, rfl⟩
    · rintro (⟨hzL, hz₀, _⟩ | ⟨hz₀, hw⟩)
      · exact ⟨hzL, hz₀⟩
      · refine ⟨?_, hz₀⟩
        by_contra hn
        have ht := hL z (by omega)
        rw [hw] at ht
        contradiction
  have hd₁ : Disjoint p q := Set.disjoint_left.mpr (by intro z hz hz'; exact (not_lt_of_ge hz.1) hz'.2.1)
  have hd₂ : Disjoint q r := Set.disjoint_left.mpr (by intro z hz hz'; simp_all [q, r])
  have he₁ := Set.ncard_union_eq hd₁ hp hq
  have he₂ := Set.ncard_union_eq hd₂ hq hr
  rw [← hi, Set.ncard_Ico, Int.card_Ico] at he₂
  have hcast : ((0 - L).toNat : ℤ) = -L := by
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  unfold charge
  rw [hu, he₁]
  change (p.ncard : ℤ) - r.ncard = ((p.ncard + q.ncard : ℕ) : ℤ) + L
  have he₂' := congrArg (fun k : ℕ => (k : ℤ)) he₂
  push_cast at he₂' ⊢
  omega

/-- Translating a fiber to the right by `ℓ` increases its charge by `ℓ`
(the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem charge_shift (ω : ℤ → Bool) (hω : HasEnds ω) (ℓ : ℤ) :
    charge (fun z => ω (z - ℓ)) = charge ω + ℓ := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hω
  have hω : HasEnds ω := ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
  let L := min (min 0 ℓ) (A + ℓ)
  have hL₀ : L ≤ 0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hLℓ : L ≤ ℓ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hLA : L ≤ A + ℓ := min_le_right _ _
  have he : HasEnds (fun z => ω (z - ℓ)) := by
    refine ⟨⟨A + ℓ, ?_⟩, ⟨B + ℓ, ?_⟩⟩
    · intro z hz; exact hA _ (by omega)
    · intro z hz; exact hB _ (by omega)
  rw [charge_from_lower_cut _ he L hL₀ (by intro z hz; exact hA _ (by omega)),
    charge_from_lower_cut ω hω (L - ℓ) (by omega) (by intro z hz; exact hA _ (by omega))]
  have hc : {z : ℤ | L ≤ z ∧ ω (z - ℓ) = true}.ncard =
      {z : ℤ | L - ℓ ≤ z ∧ ω z = true}.ncard := by
    apply Set.ncard_congr (fun z _ => z - ℓ)
    · intro z hz
      have hzL := hz.1
      exact ⟨by omega, hz.2⟩
    · intro z w hz hw h; omega
    · intro z hz
      have hzL := hz.1
      exact ⟨z + ℓ, ⟨by omega, by simpa using hz.2⟩, by omega⟩
  rw [hc]
  omega

/-- Sorting commutes with every lattice translation (the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_translate (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) (v c : ℤ × ℤ × ℤ) :
    tetris i (fun x => σ (x + v)) c = tetris i σ (c + v) := by
  have hf : fiber i (fun x => σ (x + v)) c =
      fun z => fiber i σ (c + v) (z + cubeCoord v i) := by
    funext z
    fin_cases i <;> rfl
  have hq := charge_shift (fiber i σ (c + v)) (hσ _) (-cubeCoord v i)
  simp only [sub_neg_eq_add] at hq
  have hc : cubeCoord (c + v) i = cubeCoord c i + cubeCoord v i := by
    fin_cases i <;> rfl
  simp only [tetris, sorted, hf, hq, hc]
  congr 1
  exact propext (by omega)

/-- A Tetris map preserves both tilted periods and the same slab cutoff
(the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem tetris_mem_tiltedConfigs (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (i : Fin 3) : tetris i σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  refine ⟨?_, tetris_preserves_slabs n Θ₁ Θ₂ M σ hσ i⟩
  rintro ⟨x, y, z⟩
  let c : ℤ × ℤ × ℤ := (x, y, z)
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ i
  have hp₁ : (fun x : ℤ × ℤ × ℤ => σ (x + (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)))) = σ := by
    funext x
    rcases x with ⟨a, b, d⟩
    simpa [sub_eq_add_neg, Prod.mk_add_mk] using (hσ.1 (a, b, d)).1
  have hp₂ : (fun x : ℤ × ℤ × ℤ => σ (x + (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)))) = σ := by
    funext x
    rcases x with ⟨a, b, d⟩
    simpa [sub_eq_add_neg, Prod.mk_add_mk] using (hσ.1 (a, b, d)).2
  constructor
  · have h := tetris_translate i σ hends (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) c
    rw [hp₁] at h
    simpa [c, sub_eq_add_neg, Prod.mk_add_mk] using h.symm
  · have h := tetris_translate i σ hends (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) c
    rw [hp₂] at h
    simpa [c, sub_eq_add_neg, Prod.mk_add_mk] using h.symm

private theorem graph_of_vertical_order (σ : ℤ × ℤ × ℤ → Bool)
    (he : HasFiberEnds 2 σ) (hm : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := he _
  have ha : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    exact hm (x.1, x.2, k))
  have h := congrFun (sorted_unique ω hω ω hω ha rfl) z
  have hc : charge ω = TiltedIsing.columnHeight σ x := charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hc] using h

/-- With tilted slabs, all three successive sorting images remain admissible, retain every
coordinate end, and are respectively SOS, HMSOS, and monotone surfaces
(the proof of Proposition 2.2 [`prop:sorting`]). This declaration records the
successive-image conclusions without the per-cell energy comparison. -/
theorem successive_images_periodic_without_energy (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (tetris 2 σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ i, HasFiberEnds i (tetris 2 σ)) ∧
    (tetris 1 (tetris 2 σ) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ i, HasFiberEnds i (tetris 1 (tetris 2 σ))) ∧
    (tetris 0 (tetris 1 (tetris 2 σ)) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ i, HasFiberEnds i (tetris 0 (tetris 1 (tetris 2 σ)))) ∧
    IsGraphConfiguration (tetris 2 σ) ∧
    IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
    IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) := by
  let τ := tetris 2 σ
  let κ := tetris 1 τ
  let φ := tetris 0 κ
  have hτ : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ M σ hσ 2
  have hκ : κ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ M τ hτ 1
  have hφ : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    tetris_mem_tiltedConfigs n Θ₁ Θ₂ M κ hκ 0
  have heσ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ
  have heτ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M τ hτ
  have heκ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M κ hκ
  have heφ := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ hφ
  have hmτ : AntitoneIn 2 τ := tetris_antitone_in 2 σ (heσ 2)
  have hmκ₂ : AntitoneIn 2 κ := tetris_preserves_monotone 1 2 (by decide) τ (heτ 1) hmτ
  have hmκ₁ : AntitoneIn 1 κ := tetris_antitone_in 1 τ (heτ 1)
  refine ⟨⟨hτ, heτ⟩, ⟨hκ, heκ⟩, ⟨hφ, heφ⟩, tetris_vertical_graph σ (heσ 2),
    ⟨graph_of_vertical_order κ (heκ 2) hmκ₂,
      columnHeight_antitone_x2 κ (heκ 2) hmκ₁⟩, ?_⟩
  exact ⟨tetris_antitone_in 0 κ (heκ 0),
    tetris_preserves_monotone 0 1 (by decide) κ (heκ 0) hmκ₁,
    tetris_preserves_monotone 0 2 (by decide) κ (heκ 0) hmκ₂⟩

private def fiberBondPositions (i j : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (c : ℤ × ℤ × ℤ) : Set ℤ :=
  {z | σ (setCubeCoord c i z) ≠ σ (stepCube (setCubeCoord c i z) j)}

private theorem fiberBondPositions_parallel (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (c : ℤ × ℤ × ℤ) :
    fiberBondPositions i i σ c = fiberDisagreements (fiber i σ c) := by
  ext z
  fin_cases i <;> rfl

private theorem fiberBondPositions_transverse (i j : Fin 3) (hij : i ≠ j)
    (σ : ℤ × ℤ × ℤ → Bool) (c : ℤ × ℤ × ℤ) :
    fiberBondPositions i j σ c = {z | fiber i σ c z ≠ fiber i σ (stepCube c j) z} := by
  have hc (z : ℤ) : stepCube (setCubeCoord c i z) j = setCubeCoord (stepCube c j) i z := by
    fin_cases i <;> fin_cases j <;> simp_all [stepCube, setCubeCoord, cubeCoord]
  ext z
  simp only [fiberBondPositions, fiber, hc]

private theorem transverse_positions_finite (ω ν : ℤ → Bool) (hω : HasEnds ω)
    (hν : HasEnds ν) : {z : ℤ | ω z ≠ ν z}.Finite := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hω
  obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := hν
  apply (Set.finite_Ico (min A C) (max B D)).subset
  intro z hz
  constructor
  · by_contra hn
    have ha := hA z (lt_of_lt_of_le (lt_of_not_ge hn) (min_le_left _ _))
    have hc := hC z (lt_of_lt_of_le (lt_of_not_ge hn) (min_le_right _ _))
    exact hz (ha.trans hc.symm)
  · by_contra hn
    have hb := hB z (le_trans (le_max_left _ _) (le_of_not_gt hn))
    have hd := hD z (le_trans (le_max_right _ _) (le_of_not_gt hn))
    exact hz (hb.trans hd.symm)

private theorem fiberBondPositions_finite (i j : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) (c : ℤ × ℤ × ℤ) : (fiberBondPositions i j σ c).Finite := by
  by_cases hij : i = j
  · subst j
    rw [fiberBondPositions_parallel]
    exact (fiber_disagreements_odd _ (hσ c)).1
  · rw [fiberBondPositions_transverse i j hij]
    exact transverse_positions_finite _ _ (hσ _) (hσ _)

private theorem fiberBondPositions_tetris_le (i j : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) (c : ℤ × ℤ × ℤ) :
    (fiberBondPositions i j (tetris i σ) c).ncard ≤ (fiberBondPositions i j σ c).ncard := by
  by_cases hij : i = j
  · subst j
    rw [fiberBondPositions_parallel, fiberBondPositions_parallel,
      tetris_fiber_sorted i σ hσ c, sorted_disagreements_eq_one]
    exact (fiber_disagreements_odd _ (hσ c)).2.2
  · rw [fiberBondPositions_transverse i j hij, fiberBondPositions_transverse i j hij,
      tetris_fiber_sorted i σ hσ c, tetris_fiber_sorted i σ hσ (stepCube c j)]
    obtain ⟨he, hl⟩ := sorted_transverse_disagreements (fiber i σ c)
      (fiber i σ (stepCube c j)) (hσ _) (hσ _)
    exact he.trans_le hl

private def bondsIn (D : Set (ℤ × ℤ × ℤ)) (σ : ℤ × ℤ × ℤ → Bool) :
    Set ((ℤ × ℤ × ℤ) × Fin 3) := {p | p.1 ∈ D ∧ σ p.1 ≠ σ (stepCube p.1 p.2)}

private theorem setCoord_self (i : Fin 3) (c : ℤ × ℤ × ℤ) :
    setCubeCoord c i (cubeCoord c i) = c := by fin_cases i <;> rfl

private theorem setCoord_twice (i : Fin 3) (c : ℤ × ℤ × ℤ) (z w : ℤ) :
    setCubeCoord (setCubeCoord c i z) i w = setCubeCoord c i w := by fin_cases i <;> rfl

private theorem coord_setCoord (i : Fin 3) (c : ℤ × ℤ × ℤ) (z : ℤ) :
    cubeCoord (setCubeCoord c i z) i = z := by fin_cases i <;> rfl

private theorem bondsIn_tetris_le (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds i σ) (D : Set (ℤ × ℤ × ℤ))
    (hD : ∀ c z, setCubeCoord c i z ∈ D ↔ c ∈ D) (hfin : (bondsIn D σ).Finite) :
    (bondsIn D (tetris i σ)).ncard ≤ (bondsIn D σ).ncard := by
  classical
  have hex (c : ℤ × ℤ × ℤ) (j : Fin 3) :
      ∃ f : ℤ → ℤ, (∀ z ∈ fiberBondPositions i j (tetris i σ) c,
        f z ∈ fiberBondPositions i j σ c) ∧
        Set.InjOn f (fiberBondPositions i j (tetris i σ) c) := by
    have hs := fiberBondPositions_finite i j (tetris i σ) (tetris_preserves_fiberEnds i σ hσ) c
    have ht := fiberBondPositions_finite i j σ hσ c
    have hl := fiberBondPositions_tetris_le i j σ hσ c
    have hc : (fiberBondPositions i j (tetris i σ) c).encard ≤
        (fiberBondPositions i j σ c).encard := by
      rw [← hs.cast_ncard_eq, ← ht.cast_ncard_eq]
      exact_mod_cast hl
    exact hs.exists_injOn_of_encard_le hc
  choose f hf hinj using hex
  let F : (ℤ × ℤ × ℤ) × Fin 3 → (ℤ × ℤ × ℤ) × Fin 3 := fun p =>
    (setCubeCoord p.1 i (f (setCubeCoord p.1 i 0) p.2 (cubeCoord p.1 i)), p.2)
  apply Set.ncard_le_ncard_of_injOn F _ _ hfin
  · intro p hp
    have hz : cubeCoord p.1 i ∈ fiberBondPositions i p.2 (tetris i σ) (setCubeCoord p.1 i 0) := by
      simpa [fiberBondPositions, setCoord_twice, setCoord_self] using hp.2
    have hh := hf (setCubeCoord p.1 i 0) p.2 _ hz
    refine ⟨(hD p.1 _).mpr hp.1, ?_⟩
    simpa [F, fiberBondPositions, setCoord_twice] using hh
  · intro p hp q hq heq
    have hj := congrArg (fun r : (ℤ × ℤ × ℤ) × Fin 3 => r.2) heq
    change p.2 = q.2 at hj
    have hb : setCubeCoord p.1 i 0 = setCubeCoord q.1 i 0 := by
      have h := congrArg (fun r => setCubeCoord r.1 i 0) heq
      simpa [F, setCoord_twice] using h
    have hv : f (setCubeCoord p.1 i 0) p.2 (cubeCoord p.1 i) =
        f (setCubeCoord p.1 i 0) p.2 (cubeCoord q.1 i) := by
      have h := congrArg (fun r => cubeCoord r.1 i) heq
      simpa [F, coord_setCoord, ← hb, ← hj] using h
    have hz₁ : cubeCoord p.1 i ∈ fiberBondPositions i p.2 (tetris i σ) (setCubeCoord p.1 i 0) := by
      simpa [fiberBondPositions, setCoord_twice, setCoord_self] using hp.2
    have hz₂ : cubeCoord q.1 i ∈ fiberBondPositions i p.2 (tetris i σ) (setCubeCoord p.1 i 0) := by
      rw [hb, hj]
      simpa [fiberBondPositions, setCoord_twice, setCoord_self] using hq.2
    have hz := hinj _ _ hz₁ hz₂ hv
    have hc : p.1 = q.1 := by
      calc
        p.1 = setCubeCoord (setCubeCoord p.1 i 0) i (cubeCoord p.1 i) := by
          rw [setCoord_twice, setCoord_self]
        _ = setCubeCoord (setCubeCoord q.1 i 0) i (cubeCoord q.1 i) := by rw [hb, hz]
        _ = q.1 := by rw [setCoord_twice, setCoord_self]
    exact Prod.ext hc hj

private def cellDomain (n : ℕ+) : Set (ℤ × ℤ × ℤ) :=
  {c | 0 ≤ c.1 ∧ c.1 < ((n : ℕ) : ℤ) ∧ 0 ≤ c.2.1 ∧ c.2.1 < ((n : ℕ) : ℤ)}

private theorem isingEnergy_eq_bondsIn (n : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) :
    TiltedIsing.isingEnergy n σ = (bondsIn (cellDomain n) σ).ncard := by
  unfold TiltedIsing.isingEnergy
  congr 1
  ext ⟨c, j⟩
  fin_cases j <;> simp [bondsIn, cellDomain,
    stepCube, cubeCoord, setCubeCoord, Prod.add_def, and_assoc]

private theorem cell_bonds_finite (n : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : HasFiberEnds 2 σ) : (bondsIn (cellDomain n) σ).Finite := by
  let S : Set ((ℤ × ℤ × ℤ) × Fin 3) :=
    ⋃ x ∈ Set.Ico 0 ((n : ℕ) : ℤ), ⋃ y ∈ Set.Ico 0 ((n : ℕ) : ℤ),
      ⋃ j : Fin 3, (fun z : ℤ => ((x, y, z), j)) '' fiberBondPositions 2 j σ (x, y, 0)
  have hS : S.Finite := (Set.finite_Ico _ _).biUnion (fun x _ =>
    (Set.finite_Ico _ _).biUnion (fun y _ => Set.finite_iUnion (fun j =>
      (fiberBondPositions_finite 2 j σ hσ (x, y, 0)).image _)))
  apply hS.subset
  rintro ⟨⟨x, y, z⟩, j⟩ ⟨⟨hx₀, hxn, hy₀, hyn⟩, hd⟩
  apply Set.mem_iUnion.mpr ⟨x, ?_⟩
  apply Set.mem_iUnion.mpr ⟨⟨hx₀, hxn⟩, ?_⟩
  apply Set.mem_iUnion.mpr ⟨y, ?_⟩
  apply Set.mem_iUnion.mpr ⟨⟨hy₀, hyn⟩, ?_⟩
  apply Set.mem_iUnion.mpr ⟨j, ?_⟩
  exact ⟨z, hd, rfl⟩

/-- Vertical sorting does not increase the frozen per-cell Ising energy
(the proof of Proposition 2.2 [`prop:sorting`]). The representative columns are already complete fibers. -/
theorem isingEnergy_tetris_vertical_le (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.isingEnergy n (tetris 2 σ) ≤ TiltedIsing.isingEnergy n σ := by
  have he := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 2
  rw [isingEnergy_eq_bondsIn, isingEnergy_eq_bondsIn]
  apply bondsIn_tetris_le 2 σ he (cellDomain n) _ (cell_bonds_finite n σ he)
  intro c z
  rfl

private def horizontalDomain (n Θ : ℕ+) : Set (ℤ × ℤ × ℤ) :=
  {c | 0 ≤ c.2.1 ∧ c.2.1 < ((n : ℕ) : ℤ) ∧ 0 ≤ c.2.2 ∧ c.2.2 < ((Θ : ℕ) : ℤ)}

private def rebase (n Θ : ℕ+) (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (c.1 + ((n : ℕ) : ℤ) * (c.2.2 / (Θ : ℕ)), c.2.1, c.2.2 % (Θ : ℕ))

private def unbase (n Θ : ℕ+) (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (c.1 % (n : ℕ), c.2.1, c.2.2 + ((Θ : ℕ) : ℤ) * (c.1 / (n : ℕ)))

private theorem rebase_mem (n Θ : ℕ+) (c : ℤ × ℤ × ℤ) (hc : c ∈ cellDomain n) :
    rebase n Θ c ∈ horizontalDomain n Θ := by
  have hΘ : (0 : ℤ) < (Θ : ℕ) := Int.natCast_pos.mpr Θ.pos
  exact ⟨hc.2.2.1, hc.2.2.2, Int.emod_nonneg _ (ne_of_gt hΘ), Int.emod_lt_of_pos _ hΘ⟩

private theorem unbase_mem (n Θ : ℕ+) (c : ℤ × ℤ × ℤ) (hc : c ∈ horizontalDomain n Θ) :
    unbase n Θ c ∈ cellDomain n := by
  have hn : (0 : ℤ) < (n : ℕ) := Int.natCast_pos.mpr n.pos
  exact ⟨Int.emod_nonneg _ (ne_of_gt hn), Int.emod_lt_of_pos _ hn, hc.1, hc.2.1⟩

private theorem unbase_rebase (n Θ : ℕ+) (c : ℤ × ℤ × ℤ) (hc : c ∈ cellDomain n) :
    unbase n Θ (rebase n Θ c) = c := by
  have hx₀ := hc.1
  have hxn := hc.2.1
  have hxmod : c.1 % ((n : ℕ) : ℤ) = c.1 := Int.emod_eq_of_lt hx₀ hxn
  have hxdiv : c.1 / ((n : ℕ) : ℤ) = 0 := Int.ediv_eq_zero_of_lt hx₀ hxn
  apply Prod.ext
  · simp [unbase, rebase, Int.add_mul_emod_self_left, hxmod]
  · apply Prod.ext
    · rfl
    · simp [unbase, rebase, Int.add_mul_ediv_left, hxdiv,
        Int.emod_add_mul_ediv]

private theorem rebase_unbase (n Θ : ℕ+) (c : ℤ × ℤ × ℤ) (hc : c ∈ horizontalDomain n Θ) :
    rebase n Θ (unbase n Θ c) = c := by
  have hz₀ := hc.2.2.1
  have hzΘ := hc.2.2.2
  have hzmod : c.2.2 % ((Θ : ℕ) : ℤ) = c.2.2 := Int.emod_eq_of_lt hz₀ hzΘ
  have hzdiv : c.2.2 / ((Θ : ℕ) : ℤ) = 0 := Int.ediv_eq_zero_of_lt hz₀ hzΘ
  apply Prod.ext
  · simp [unbase, rebase, Int.add_mul_ediv_left, hzdiv,
      Int.emod_add_mul_ediv]
  · apply Prod.ext
    · rfl
    · simp [unbase, rebase, Int.add_mul_emod_self_left, hzmod]

private theorem rebase_spin (n Θ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (hp : Function.Periodic σ (((n : ℕ) : ℤ), 0, -((Θ : ℕ) : ℤ)))
    (c : ℤ × ℤ × ℤ) : σ (rebase n Θ c) = σ c := by
  have h := hp.zsmul (c.2.2 / ((Θ : ℕ) : ℤ)) c
  have he : c + (c.2.2 / ((Θ : ℕ) : ℤ)) •
      (((n : ℕ) : ℤ), 0, -((Θ : ℕ) : ℤ)) = rebase n Θ c := by
    rcases c with ⟨x, y, z⟩
    simp [rebase, Prod.smul_mk, Prod.mk_add_mk,
      Int.emod_def, mul_comm, sub_eq_add_neg]
  rw [he] at h
  exact h

private theorem rebase_bond (n Θ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (hp : Function.Periodic σ (((n : ℕ) : ℤ), 0, -((Θ : ℕ) : ℤ)))
    (c : ℤ × ℤ × ℤ) (j : Fin 3) :
    (σ (rebase n Θ c) ≠ σ (stepCube (rebase n Θ c) j)) ↔
      (σ c ≠ σ (stepCube c j)) := by
  rw [rebase_spin n Θ σ hp c]
  have h := hp.zsmul (c.2.2 / ((Θ : ℕ) : ℤ)) (stepCube c j)
  have he : stepCube c j + (c.2.2 / ((Θ : ℕ) : ℤ)) •
      (((n : ℕ) : ℤ), 0, -((Θ : ℕ) : ℤ)) = stepCube (rebase n Θ c) j := by
    rcases c with ⟨x, y, z⟩
    fin_cases j <;> simp [rebase, stepCube, setCubeCoord, cubeCoord,
      Prod.smul_mk, Prod.mk_add_mk, Int.emod_def, sub_eq_add_neg] <;> constructor <;> ring
  rw [he] at h
  rw [h]

private theorem rebase_bonds_image (n Θ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (hp : Function.Periodic σ (((n : ℕ) : ℤ), 0, -((Θ : ℕ) : ℤ))) :
    (fun p : (ℤ × ℤ × ℤ) × Fin 3 => (rebase n Θ p.1, p.2)) '' bondsIn (cellDomain n) σ =
      bondsIn (horizontalDomain n Θ) σ := by
  ext p
  constructor
  · rintro ⟨⟨c, j⟩, ⟨hc, hd⟩, rfl⟩
    exact ⟨rebase_mem n Θ c hc, (rebase_bond n Θ σ hp c j).mpr hd⟩
  · rintro ⟨hc, hd⟩
    refine ⟨(unbase n Θ p.1, p.2), ⟨unbase_mem n Θ p.1 hc, ?_⟩, ?_⟩
    · apply (rebase_bond n Θ σ hp (unbase n Θ p.1) p.2).mp
      simpa [rebase_unbase n Θ p.1 hc] using hd
    · simp [rebase_unbase n Θ p.1 hc]

private theorem rebase_bonds_ncard (n Θ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (hp : Function.Periodic σ (((n : ℕ) : ℤ), 0, -((Θ : ℕ) : ℤ))) :
    (bondsIn (cellDomain n) σ).ncard = (bondsIn (horizontalDomain n Θ) σ).ncard := by
  rw [← rebase_bonds_image n Θ σ hp]
  symm
  apply Set.InjOn.ncard_image
  intro p hp' q hq' he
  have hc := congrArg (fun r : (ℤ × ℤ × ℤ) × Fin 3 => unbase n Θ r.1) he
  have hj := congrArg (fun r : (ℤ × ℤ × ℤ) × Fin 3 => r.2) he
  simp only [unbase_rebase n Θ p.1 hp'.1, unbase_rebase n Θ q.1 hq'.1] at hc
  exact Prod.ext hc hj

private theorem isingEnergy_tetris_first_le (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    TiltedIsing.isingEnergy n (tetris 0 σ) ≤ TiltedIsing.isingEnergy n σ := by
  have hτ := tetris_mem_tiltedConfigs n Θ₁ Θ₂ M σ hσ 0
  have hp (τ : ℤ × ℤ × ℤ → Bool) (hτ : τ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
      Function.Periodic τ (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) := by
    rintro ⟨x, y, z⟩
    simpa [Prod.mk_add_mk, sub_eq_add_neg] using (hτ.1 (x, y, z)).1
  rw [isingEnergy_eq_bondsIn, isingEnergy_eq_bondsIn,
    rebase_bonds_ncard n Θ₁ _ (hp _ hτ), rebase_bonds_ncard n Θ₁ _ (hp _ hσ)]
  have hfin : (bondsIn (horizontalDomain n Θ₁) σ).Finite := by
    rw [← rebase_bonds_image n Θ₁ σ (hp _ hσ)]
    exact (cell_bonds_finite n σ (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 2)).image _
  apply bondsIn_tetris_le 0 σ (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 0)
    (horizontalDomain n Θ₁) _ hfin
  intro c z
  rfl

private def swapXY (c : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (c.2.1, c.1, c.2.2)

private def swapDir : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem swapXY_twice (c : ℤ × ℤ × ℤ) : swapXY (swapXY c) = c := rfl

private theorem swapDir_twice (j : Fin 3) : swapDir (swapDir j) = j := by
  simp [swapDir]

private theorem swapXY_step (c : ℤ × ℤ × ℤ) (j : Fin 3) :
    swapXY (stepCube c j) = stepCube (swapXY c) (swapDir j) := by
  fin_cases j <;> simp [swapXY, swapDir, stepCube, setCubeCoord, cubeCoord, Equiv.swap_apply_def]

private theorem swapXY_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (fun c => σ (swapXY c)) ∈ TiltedIsing.tiltedConfigs n Θ₂ Θ₁ M := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact ⟨(hσ.1 (swapXY c)).2, (hσ.1 (swapXY c)).1⟩
  · intro c hc
    apply hσ.2.1 (swapXY c)
    simpa [TiltedIsing.InBottomSlab, swapXY, add_comm] using hc
  · intro c hc
    apply hσ.2.2 (swapXY c)
    simpa [TiltedIsing.InTopSlab, swapXY, add_comm] using hc

private theorem energy_swapXY (n : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) :
    TiltedIsing.isingEnergy n (fun c => σ (swapXY c)) = TiltedIsing.isingEnergy n σ := by
  rw [isingEnergy_eq_bondsIn, isingEnergy_eq_bondsIn]
  apply Set.ncard_congr (fun p _ => (swapXY p.1, swapDir p.2))
  · intro p hp
    refine ⟨⟨hp.1.2.2.1, hp.1.2.2.2, hp.1.1, hp.1.2.1⟩, ?_⟩
    simpa [swapXY_step] using hp.2
  · intro p q hp hq he
    have h := congrArg (fun r : (ℤ × ℤ × ℤ) × Fin 3 => (swapXY r.1, swapDir r.2)) he
    simpa [swapXY_twice, swapDir_twice] using h
  · intro p hp
    refine ⟨(swapXY p.1, swapDir p.2), ?_, ?_⟩
    · refine ⟨⟨hp.1.2.2.1, hp.1.2.2.2, hp.1.1, hp.1.2.1⟩, ?_⟩
      simpa [swapXY_step, swapXY_twice, swapDir_twice] using hp.2
    · simp [swapXY_twice, swapDir_twice]

/-- Sorting in any coordinate direction does not increase the frozen per-cell energy
(the proof of Proposition 2.2 [`prop:sorting`]). Horizontal fibers are regrouped through a
bijection from the frozen bond representatives to complete-fiber representatives. -/
theorem isingEnergy_tetris_le (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (i : Fin 3) : TiltedIsing.isingEnergy n (tetris i σ) ≤ TiltedIsing.isingEnergy n σ := by
  fin_cases i
  · exact isingEnergy_tetris_first_le n Θ₁ Θ₂ M σ hσ
  · have h := isingEnergy_tetris_first_le n Θ₂ Θ₁ M (fun c => σ (swapXY c))
      (swapXY_mem n Θ₁ Θ₂ M σ hσ)
    have ht : tetris 0 (fun c => σ (swapXY c)) = fun c => tetris 1 σ (swapXY c) := rfl
    rw [ht, energy_swapXY, energy_swapXY] at h
    exact h
  · exact isingEnergy_tetris_vertical_le n Θ₁ Θ₂ M σ hσ

/-- The three successive images retain the same tilted periods and slabs, have all coordinate
ends, produce SOS, HMSOS, and monotone surfaces, and have non-increasing per-cell energy
(the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem successive_images_periodic (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    (tetris 2 σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ i, HasFiberEnds i (tetris 2 σ)) ∧
    (tetris 1 (tetris 2 σ) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ i, HasFiberEnds i (tetris 1 (tetris 2 σ))) ∧
    (tetris 0 (tetris 1 (tetris 2 σ)) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ i, HasFiberEnds i (tetris 0 (tetris 1 (tetris 2 σ)))) ∧
    IsGraphConfiguration (tetris 2 σ) ∧
    IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
    IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) ∧
    TiltedIsing.isingEnergy n (tetris 2 σ) ≤ TiltedIsing.isingEnergy n σ ∧
    TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ)) ≤ TiltedIsing.isingEnergy n (tetris 2 σ) ∧
    TiltedIsing.isingEnergy n (tetris 0 (tetris 1 (tetris 2 σ))) ≤
      TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ)) := by
  obtain ⟨hτ, hκ, hφ, hg, hh, hm⟩ :=
    successive_images_periodic_without_energy n Θ₁ Θ₂ M σ hσ
  exact ⟨hτ, hκ, hφ, hg, hh, hm,
    isingEnergy_tetris_le n Θ₁ Θ₂ M σ hσ 2,
    isingEnergy_tetris_le n Θ₁ Θ₂ M (tetris 2 σ) hτ.1 1,
    isingEnergy_tetris_le n Θ₁ Θ₂ M (tetris 1 (tetris 2 σ)) hκ.1 0⟩

/-- The periodic sorting proposition: charge preservation, prescribed ends, admissibility with
unchanged periods and cutoff, per-cell energy decrease, preservation of existing coordinate
monotonicities, and the three successive surface conclusions
(the proof of Proposition 2.2 [`prop:sorting`]). -/
theorem sorting_periodic (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (i : Fin 3) :
    (∀ j, HasFiberEnds j σ) ∧
    tetris i σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
    (∀ c, charge (fiber i (tetris i σ) c) = charge (fiber i σ c)) ∧
    TiltedIsing.isingEnergy n (tetris i σ) ≤ TiltedIsing.isingEnergy n σ ∧
    (∀ j, j ≠ i → AntitoneIn j σ → AntitoneIn j (tetris i σ)) ∧
    (tetris 2 σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ j, HasFiberEnds j (tetris 2 σ)) ∧
    (tetris 1 (tetris 2 σ) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ j, HasFiberEnds j (tetris 1 (tetris 2 σ))) ∧
    (tetris 0 (tetris 1 (tetris 2 σ)) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      ∀ j, HasFiberEnds j (tetris 0 (tetris 1 (tetris 2 σ)))) ∧
    IsGraphConfiguration (tetris 2 σ) ∧
    IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
    IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) ∧
    TiltedIsing.isingEnergy n (tetris 2 σ) ≤ TiltedIsing.isingEnergy n σ ∧
    TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ)) ≤ TiltedIsing.isingEnergy n (tetris 2 σ) ∧
    TiltedIsing.isingEnergy n (tetris 0 (tetris 1 (tetris 2 σ))) ≤
      TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ)) := by
  have he := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ
  have hl := sorting_plane_local i σ (he i)
  exact ⟨he, tetris_mem_tiltedConfigs n Θ₁ Θ₂ M σ hσ i, hl.1,
    isingEnergy_tetris_le n Θ₁ Θ₂ M σ hσ i, hl.2.2.2.2,
    successive_images_periodic n Θ₁ Θ₂ M σ hσ⟩

end TiltedIsing.Impl.Tetris

end

/-!
## b statements

The statements below are copied verbatim from the declarations above.

### hasFiberEnds_of_tiltedConfigs

```lean
theorem hasFiberEnds_of_tiltedConfigs (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
 (i: Fin 3): HasFiberEnds i σ
```

Source: the proof of Proposition 2.2 [`prop:sorting`], periodic end clause; supplies the slab hypothesis.
- Quantified size and positive windings: `(n Θ₁ Θ₂ : ℕ+)`.
- Quantified slab cutoff and configuration: `(M: ℕ)` and `σ`.
- Tilted periodicity: `hσ` unfolds to the two periods in `tiltedConfigs`.
- Fixed occupied and vacant slabs: the second and third clauses of `hσ`.
- Every sorting direction: `(i: Fin 3)`; 0, 1, 2 denote source directions 1, 2, 3.
- Every coordinate line and its occupied/vacant ends: `HasFiberEnds i σ`.
- Constant scope: no new constants or assumptions.

### tetris_mem_tiltedConfigs

```lean
theorem tetris_mem_tiltedConfigs (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
 (i: Fin 3): tetris i σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
```

Source: the proof of Proposition 2.2 [`prop:sorting`] and the intermediate admissibility used in the proof of Proposition 2.2 [`prop:sorting`].
- Quantified size and positive windings: `(n Θ₁ Θ₂ : ℕ+)`.
- Quantified cutoff and configuration: `M` and `σ`.
- Both periods and both prescribed slabs: `hσ`.
- Each sorting direction: `(i: Fin 3)`.
- Same periods and same slab cutoff after sorting: membership in the same `tiltedConfigs n Θ₁ Θ₂ M`.
- Constant scope: the original `n`, `Θ₁`, `Θ₂`, `M` are unchanged.

### isingEnergy_tetris_le

```lean
theorem isingEnergy_tetris_le (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
 (i: Fin 3): TiltedIsing.isingEnergy n (tetris i σ) ≤ TiltedIsing.isingEnergy n σ
```

Source: the proof of Proposition 2.2 [`prop:sorting`].
- Quantified size and positive windings: `(n Θ₁ Θ₂ : ℕ+)`.
- Quantified cutoff and configuration: `M` and `σ`.
- Tilted periodicity and fixed slabs: `hσ`.
- Finite energy per cell: follows from `hσ`; `cell_bonds_finite` proves finiteness, so no extra premise.
- Each sorting direction: `(i: Fin 3)`.
- Per-cell disagreeing-bond comparison: `isingEnergy n (tetris i σ) ≤ isingEnergy n σ`.
- Every fiber orbit and neighboring-fiber-pair orbit is counted: `rebase_bonds_ncard` gives the
 representative bijection, and `bondsIn_tetris_le` applies the longitudinal/pairwise estimates.
- Constant scope: no new constants.

### successive_images_periodic

```lean
theorem successive_images_periodic (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M):
 (tetris 2 σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
 ∀ i, HasFiberEnds i (tetris 2 σ)) ∧
 (tetris 1 (tetris 2 σ) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
 ∀ i, HasFiberEnds i (tetris 1 (tetris 2 σ))) ∧
 (tetris 0 (tetris 1 (tetris 2 σ)) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
 ∀ i, HasFiberEnds i (tetris 0 (tetris 1 (tetris 2 σ)))) ∧
 IsGraphConfiguration (tetris 2 σ) ∧
 IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
 IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) ∧
 TiltedIsing.isingEnergy n (tetris 2 σ) ≤ TiltedIsing.isingEnergy n σ ∧
 TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ)) ≤ TiltedIsing.isingEnergy n (tetris 2 σ) ∧
 TiltedIsing.isingEnergy n (tetris 0 (tetris 1 (tetris 2 σ))) ≤
 TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ))
```

Source: the proof of Proposition 2.2 [`prop:sorting`], successive-images and periodic intermediate-ends nodes.
- Quantified size and positive windings: `(n Θ₁ Θ₂ : ℕ+)`.
- Quantified cutoff and input: `M`, `σ`; the corrected periodic hypothesis is `hσ`.
- Order T₃, then T₂, then T₁: the nested `tetris 2`, `tetris 1`, `tetris 0` expressions.
- Same periods and slabs at every stage: membership in `tiltedConfigs n Θ₁ Θ₂ M` in conjuncts 1–3.
- Intermediate ends needed by the next map: `∀ i, HasFiberEnds i ...` in conjuncts 1–3.
- SOS image: `IsGraphConfiguration (tetris 2 σ)`.
- HMSOS image: `IsHMSOSSurface (tetris 1 (tetris 2 σ))`.
- Monotone image: `IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ)))`.
- Non-increasing energy at every step: the final three inequalities.
- Constant scope: original parameters at every stage.

### sorting_periodic

```lean
theorem sorting_periodic (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
 (i: Fin 3):
 (∀ j, HasFiberEnds j σ) ∧
 tetris i σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
 (∀ c, charge (fiber i (tetris i σ) c) = charge (fiber i σ c)) ∧
 TiltedIsing.isingEnergy n (tetris i σ) ≤ TiltedIsing.isingEnergy n σ ∧
 (∀ j, j ≠ i → AntitoneIn j σ → AntitoneIn j (tetris i σ)) ∧
 (tetris 2 σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
 ∀ j, HasFiberEnds j (tetris 2 σ)) ∧
 (tetris 1 (tetris 2 σ) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
 ∀ j, HasFiberEnds j (tetris 1 (tetris 2 σ))) ∧
 (tetris 0 (tetris 1 (tetris 2 σ)) ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
 ∀ j, HasFiberEnds j (tetris 0 (tetris 1 (tetris 2 σ)))) ∧
 IsGraphConfiguration (tetris 2 σ) ∧
 IsHMSOSSurface (tetris 1 (tetris 2 σ)) ∧
 IsMonotoneSurface (tetris 0 (tetris 1 (tetris 2 σ))) ∧
 TiltedIsing.isingEnergy n (tetris 2 σ) ≤ TiltedIsing.isingEnergy n σ ∧
 TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ)) ≤ TiltedIsing.isingEnergy n (tetris 2 σ) ∧
 TiltedIsing.isingEnergy n (tetris 0 (tetris 1 (tetris 2 σ))) ≤
 TiltedIsing.isingEnergy n (tetris 1 (tetris 2 σ))
```

Source: Proposition 2.2 [`prop:sorting`] and its proof, periodic version.
- Quantified size and positive windings: `(n Θ₁ Θ₂ : ℕ+)`.
- Quantified cutoff and input: `M`, `σ`; the corrected periodic hypothesis is `hσ`.
- Every sorting direction: `(i: Fin 3)`.
- All input ends: first conjunct, `∀ j, HasFiberEnds j σ`.
- Period and slab preservation: second conjunct, membership in the original `tiltedConfigs`.
- Charge of every i-fiber: `∀ c, charge (fiber i (tetris i σ) c) = charge (fiber i σ c)`.
- Non-increase of bonds per cell: the first energy inequality.
- Each other previously monotone coordinate: `∀ j, j ≠ i → AntitoneIn j σ → ...`.
- All three successive images keep their periods, slabs, and ends: the next three paired conjuncts.
- SOS, HMSOS, and monotone surfaces: the three named surface predicates.
- Energy decreases through the sequence: the final three inequalities.
- Constant scope: no new constants; all memberships use the same parameters.

Changed file: `TiltedIsing/Impl/Tetris/SortingPeriodic.lean` only.
Approach: real affine slab bounds give ends and preserve the same cutoff. A finite lower-cut
formula proves charge translation. Translation equivariance preserves both periods. The local
bond estimates give injections on complete fibers. For horizontal sorting, `rebase` and `unbase`
biject the frozen cell with complete fibers over `0 ≤ y < n`, `0 ≤ z < Θ₁`; periodicity transports
both endpoints of every bond. Exchanging the horizontal axes treats the second direction.

Checks:

```text
'TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.tetris_preserves_slabs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.charge_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.tetris_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.tetris_mem_tiltedConfigs' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.successive_images_periodic_without_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'TiltedIsing.Impl.Tetris.isingEnergy_tetris_vertical_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.isingEnergy_tetris_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.successive_images_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Tetris.sorting_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Existing (Proposition 2.2 [`prop:sorting`]; the proof of Proposition 2.2 [`prop:sorting`]: the proof uses the slabs)
is handled by membership in `tiltedConfigs`. Existing concerns the plane successive-image
claim (the proof of Proposition 2.2 [`prop:sorting`]); the same slab membership is proved at every periodic stage here.
-/
