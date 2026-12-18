-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedPattern

/-! # The rooted sums of the `fat` and `thin` shifted group activities

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  For a finite family `L` of genuine groups through a triangle
`x` (all `fat`, resp. all `thin`), the sum of `exp(κ|P(g)| - t E(g))` is at most `(r q)^k/(1 - r q)`,
with the per-pattern factor `q` of the positive budget (resp. of the `thin` envelope with half the energy
reserved), the rooted count `r^s` of the patterns and the minimal size `k` (`k = ⌈√β⌉` for `fat`, `k = 1`
for `thin`).  This is the fibre-by-fibre argument of the proof of Lemma 4.12 [`lem:marked-union-envelopes`], applied to the interface groups.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology MeasureTheory TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ}

/-- **The rooted `fat` sum** (eq. (6.37) [`eq:interface-perturbed-marked-two-copy-budget`]).  There are `c > 0`, a rate `→ 0`, `β₁`, `C_b > 0`, `t₀`
such that for `β ≥ β₁`, `t ≥ t₀`, `n` with `R_β ≤ c · systole`, every finite family `L` of genuine
`fat` groups through `x` and every coefficient `κ` with `e^{rate} e^{κ + C_b e^{-t/64}} < 1`:
`∑_{g ∈ L} exp(κ|P(g)| - t E(g)) ≤ (r q)^B/(1 - r q)`, `B = ⌈√β⌉`. -/
theorem interfaceFatRootedSum_le (U : InterfacePerturbation C₀) :
    ∃ (c : ℝ) (rate : ℝ → ℝ) (β₁ Cb t₀ : ℝ), 0 < c ∧ Tendsto rate atTop (𝓝 0) ∧ 0 < Cb ∧
      ∀ β : ℝ, β₁ ≤ β → ∀ t : ℝ, t₀ ≤ t → ∀ {n Θ₁ Θ₂ : ℕ+}
        (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ → 2 < flatTorusSystole n Θ₁ Θ₂ →
        ∀ (κ : ℝ) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
          (L : Finset (Finset (Finset (InterfaceAtomOf M)))),
        (∀ g ∈ L, interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g ∧
          ¬ interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
            (interfaceWitnessEnlargement U β M) g ∧
          x ∈ interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) →
        Real.exp (rate β) * Real.exp (κ + interfacePositiveBudgetRate Cb t) < 1 →
        ∑ g ∈ L, Real.exp (κ * ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card : ℝ) -
            t * interfacePerturbedGroupEnergy g) ≤
          (Real.exp (rate β) * Real.exp (κ + interfacePositiveBudgetRate Cb t)) ^ (2 * ⌈Real.sqrt β⌉₊) /
            (1 - Real.exp (rate β) * Real.exp (κ + interfacePositiveBudgetRate Cb t)) := by
  obtain ⟨Cb, t₀, hCb, hpat⟩ := interfaceGroupPatternSum_le (C₀ := C₀)
  obtain ⟨c, rate, β₁', hc, hcc, hrate, hcount⟩ := interfaceFatPatternCount_le U
  obtain ⟨β₀, hpres⟩ := interfaceGenuine_presentation U
  refine ⟨c, rate, max β₁' β₀, Cb, t₀, hc, hrate, hCb, ?_⟩
  intro β hβ t ht n Θ₁ Θ₂ M hs hs2 κ x L hL hrq
  have hβ1 : β₁' ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : β₀ ≤ β := (le_max_right _ _).trans hβ
  have hsys0 : 0 ≤ flatTorusSystole n Θ₁ Θ₂ := by
    linarith [flatTorusSystole_ge_third n Θ₁ Θ₂, (by positivity : (0 : ℝ) < n)]
  have hscc : historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ :=
    hs.trans (mul_le_mul_of_nonneg_right hcc hsys0)
  have hE := interfaceWitnessEnlargement_props U β M
  have href : ∀ g : Finset (Finset (InterfaceAtomOf M)),
      (↑(mixedFamilyPattern (interfaceWitnessEnlargement U β M) g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 :=
    fun g q hq => interfaceGroupPattern_mem_reference hE g (Finset.mem_coe.mp hq)
  have hsize : ∀ g ∈ L, (2 * ⌈Real.sqrt β⌉₊) ≤ (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card := by
    intro g hg
    obtain ⟨hgen, hfat, -⟩ := hL g hg
    have h := (hpres β hβ0 M hscc hs2 g hgen hfat).1
    rw [faceSetTiles_card (href g)] at h
    have h' : (((2 * ⌈Real.sqrt β⌉₊) : ℕ) : ℝ) ≤ (((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card : ℕ) : ℝ) := by
      simpa [interfaceHistoryBudget, historyBudget] using h
    exact_mod_cast h'
  refine rootedSum_le_of_patternBounds L (fun g => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)
    Finset.card _ (2 * ⌈Real.sqrt β⌉₊) (Real.exp (rate β)) (Real.exp (κ + interfacePositiveBudgetRate Cb t))
    (Real.exp_nonneg _) (Real.exp_nonneg _) hrq hsize ?_ ?_
  · intro g hg
    have h := hpat t ht U β M κ (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)
      (fun _ => True) L (fun g hg => (hL g hg).1) (href g)
    simp only [and_true] at h
    have hcongr : ∑ g' ∈ L.filter (fun g' => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g' =
          mixedFamilyPattern (interfaceWitnessEnlargement U β M) g),
        Real.exp (κ * ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g').card : ℝ) -
          t * interfacePerturbedGroupEnergy g') =
        ∑ g' ∈ L.filter (fun g' => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g' =
          mixedFamilyPattern (interfaceWitnessEnlargement U β M) g),
        Real.exp (κ * ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card : ℝ) -
          t * interfacePerturbedGroupEnergy g') :=
      Finset.sum_congr rfl fun g' hg' => by rw [(Finset.mem_filter.mp hg').2]
    refine hcongr.trans_le (h.trans (le_of_eq ?_))
    rw [← Real.exp_nat_mul]
    ring_nf
  · intro s
    by_cases hsB : (2 * ⌈Real.sqrt β⌉₊) ≤ s
    · have hsB' : interfaceHistoryBudget β ≤ (s : ℝ) := by
        have : (((2 * ⌈Real.sqrt β⌉₊) : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsB
        simpa [interfaceHistoryBudget, historyBudget] using this
      have h := hcount β hβ1 M hs hs2 x (L.image fun g => mixedFamilyPattern
        (interfaceWitnessEnlargement U β M) g) (by
          intro Q hQ
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hQ
          obtain ⟨hgen, hfat, hx⟩ := hL g hg
          exact ⟨g, hgen, hfat, rfl, hx⟩) s hsB'
      rw [← Real.exp_nat_mul]
      refine h.trans (le_of_eq ?_)
      ring_nf
    · have hempty : ((L.image fun g => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).filter
          (fun v => v.card = s)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hvs
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
        exact hsB (hvs ▸ hsize g hg)
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact pow_nonneg (Real.exp_nonneg _) _

/-- **The rooted `thin` sum** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): for `ts ≥ 0`, `t₀ ≤ ts/2`, every finite family `L` of
genuine `thin` groups through `x` and every coefficient `κ` with `729 q < 1`,
`q = exp(κ - (ts/2) d_β/(2B) + C_b e^{-ts/128})`:
`∑_{g ∈ L} exp(κ|P(g)| - ts E(g)) ≤ 729 q/(1 - 729 q)`. -/
theorem interfaceThinRootedSum_le (U : InterfacePerturbation C₀) :
    ∃ Cb t₀ : ℝ, 0 < Cb ∧ ∀ β : ℝ, 0 < interfaceHistoryBudget β → ∀ t : ℝ, 0 ≤ t → t₀ ≤ t / 2 →
      ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (κ : ℝ)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (L : Finset (Finset (Finset (InterfaceAtomOf M)))),
      (∀ g ∈ L, interfaceGenuineGroup (interfaceWitnessEnlargement U β M) g ∧
        interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
          (interfaceWitnessEnlargement U β M) g ∧
        x ∈ interfaceFaceFootprint (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)) →
      (729 : ℝ) * Real.exp (κ - (t / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
        interfacePositiveBudgetRate Cb (t / 2)) < 1 →
      ∑ g ∈ L, Real.exp (κ * ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card : ℝ) -
          t * interfacePerturbedGroupEnergy g) ≤
        ((729 : ℝ) * Real.exp (κ - (t / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
          interfacePositiveBudgetRate Cb (t / 2))) ^ 1 /
        (1 - (729 : ℝ) * Real.exp (κ - (t / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
          interfacePositiveBudgetRate Cb (t / 2))) := by
  obtain ⟨Cb, t₀, hCb, hpat⟩ := interfaceThinGroupPatternSum_le (C₀ := C₀)
  refine ⟨Cb, t₀, hCb, ?_⟩
  intro β hB t ht ht₀ n Θ₁ Θ₂ M κ x L hL hrq
  have hE := interfaceWitnessEnlargement_props U β M
  have href : ∀ g : Finset (Finset (InterfaceAtomOf M)),
      (↑(mixedFamilyPattern (interfaceWitnessEnlargement U β M) g) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
        interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 :=
    fun g q hq => interfaceGroupPattern_mem_reference hE g (Finset.mem_coe.mp hq)
  have hsize : ∀ g ∈ L, 1 ≤ (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card := by
    intro g hg
    obtain ⟨-, -, hx⟩ := hL g hg
    obtain ⟨q, hq, -⟩ := mem_interfaceFaceFootprint.mp hx
    exact Finset.card_pos.mpr ⟨q, hq⟩
  have h729 : (0 : ℝ) ≤ 729 := by norm_num
  refine rootedSum_le_of_patternBounds L (fun g => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g)
    Finset.card _ 1 729 (Real.exp (κ - (t / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
      interfacePositiveBudgetRate Cb (t / 2))) h729 (Real.exp_nonneg _) hrq hsize ?_ ?_
  · intro g hg
    have h := hpat t ht ht₀ U β hB M κ (mixedFamilyPattern (interfaceWitnessEnlargement U β M) g) L
      (fun g hg => (hL g hg).1) (href g)
    have hfilter : L.filter (fun g' => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g' =
        mixedFamilyPattern (interfaceWitnessEnlargement U β M) g) =
        L.filter (fun g' => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g' =
          mixedFamilyPattern (interfaceWitnessEnlargement U β M) g ∧
          interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
            (interfaceWitnessEnlargement U β M) g') := by
      apply Finset.filter_congr
      intro g' hg'
      exact ⟨fun h => ⟨h, (hL g' hg').2.1⟩, fun h => h.1⟩
    rw [hfilter]
    have hcongr : ∑ g' ∈ L.filter (fun g' => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g' =
          mixedFamilyPattern (interfaceWitnessEnlargement U β M) g ∧
          interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
            (interfaceWitnessEnlargement U β M) g'),
        Real.exp (κ * ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g').card : ℝ) -
          t * interfacePerturbedGroupEnergy g') =
        ∑ g' ∈ L.filter (fun g' => mixedFamilyPattern (interfaceWitnessEnlargement U β M) g' =
          mixedFamilyPattern (interfaceWitnessEnlargement U β M) g ∧
          interfacePerturbedGeometricGroupIsThin β (interfaceHistoryBudget β)
            (interfaceWitnessEnlargement U β M) g'),
        Real.exp (κ * ((mixedFamilyPattern (interfaceWitnessEnlargement U β M) g).card : ℝ) -
          t * interfacePerturbedGroupEnergy g') :=
      Finset.sum_congr rfl fun g' hg' => by rw [(Finset.mem_filter.mp hg').2.1]
    refine hcongr.trans_le (h.trans (le_of_eq ?_))
    rw [← Real.exp_nat_mul]
    ring_nf
  · intro s
    exact interfaceThinPatternCount_le U β M x (L.image fun g => mixedFamilyPattern
      (interfaceWitnessEnlargement U β M) g) (by
        intro Q hQ
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hQ
        obtain ⟨hgen, -, hx⟩ := hL g hg
        exact ⟨g, hgen, rfl, hx⟩) s

end
end TiltedIsing.Impl.Interface
