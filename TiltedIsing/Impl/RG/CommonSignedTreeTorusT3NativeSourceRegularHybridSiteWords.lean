-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PeriodizedReadout
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellIncomingWords
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import Mathlib.Tactic

/-! # The periodized sourced slot as absolute site words

The source slot of the two-slot hybrid input is the phased periodization
`GridModes.periodizedSource` of a raw kernel. Before the slow projection it is
the absolute site-word polynomial `hmsosSampledShell_absoluteWordPolynomial` of
the phased absolute site-word row `GridModes.sourceWordRow`, which carries the
relative periodization of every leg, the leg gauge and the factorial, provided
the raw kernel vanishes in odd degree. No summability and no translation
covariance is used.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

local notation "Pt" => ℤ × ℤ

/-- The phased absolute site-word row of a raw kernel `K` on the grid `F`:
on a word of even length `f = 2(k+1)` with legs `ℓ` at quotient sites `x`, the
phased relative periodization of `K f ℓ` at `x`, times the leg gauges, divided
by `f!`. -/
@[expose] noncomputable def GridModes.sourceWordRow {n : ℕ} (F : GridModes n) (K : Raw) :
    letI := F.sites
    HmsosSampledShellAbsoluteWord F.period n → ℂ :=
  letI := F.sites
  fun w =>
    ((2 * (w.1.val + 1)).factorial : ℂ)⁻¹ *
      (finiteVolumeRelativePeriodization F.period
          (fun i => F.legBoundaryCharacter (w.2 i).1.1)
          (K (2 * (w.1.val + 1)) (fun i => (w.2 i).1)) (fun i => (w.2 i).2) *
        ∏ i, finiteVolumeBBFLegGauge F.period F.twist (w.2 i).1.1 (w.2 i).2)

/-- One ordered leg word of the periodized source, read in absolute site
words. This is `GridModes.source_word_eq_periodizedSiteWords` with the
periodized row in place of the sampled row, so no summability is needed. -/
theorem GridModes.periodizedRow_word_eq_siteWords {n f : ℕ}
    (F : GridModes n) (a : Fin f → JetLeg) (bulk : (Fin f → Pt) → ℂ) :
    letI _sites := F.sites
    let Γ := F.period
    let τ := F.twist
    let ψ := finiteVolumeBBFGridField Γ F.index
    let face (χ : Fin f → AddChar (Pt ⧸ Γ) ℂ) (i : Fin f) :=
      finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (a i).1, χ i)
    let finite := finiteVolumeRelativePeriodization Γ (fun i => F.legBoundaryCharacter (a i).1) bulk
    let gauge (x : Fin f → Pt ⧸ Γ) := ∏ i, finiteVolumeBBFLegGauge Γ τ (a i).1 (x i)
    (∑ χ : Fin f → AddChar (Pt ⧸ Γ) ℂ,
      ((∑ y : Fin f → Pt ⧸ Γ, finite y *
          ∏ i, finiteVolumeJetChargeCharacter (a i).1 (face χ i)
            (infraredTorusImageEquiv Γ (y i, 0))) *
        jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) (face χ)) •
        ExteriorAlgebra.ιMulti ℂ f (fun i => ψ (a i).1 (χ i))) =
    ∑ x : Fin f → Pt ⧸ Γ, (finite x * gauge x) •
      ExteriorAlgebra.ιMulti ℂ f (fun i =>
        finiteVolumeBBFSiteField Γ τ ψ (a i).1 (a i).2 (x i)) := by
  let _sites := F.sites
  intro Γ τ ψ face finite gauge
  let test (χ : Fin f → AddChar (Pt ⧸ Γ) ℂ) (i : Fin f) :=
    finiteVolumeBBFCharge (a i).1 (χ i)
  let factor (χ : Fin f → AddChar (Pt ⧸ Γ) ℂ) :=
    jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) (face χ)
  let wedge (χ : Fin f → AddChar (Pt ⧸ Γ) ℂ) :=
    ExteriorAlgebra.ιMulti ℂ f (fun i => ψ (a i).1 (χ i))
  have hSite (x : Fin f → Pt ⧸ Γ) :
      ExteriorAlgebra.ιMulti ℂ f
        (fun i => finiteVolumeBBFSiteField Γ τ ψ (a i).1 (a i).2 (x i)) =
        ∑ χ, (factor χ * ∏ i, test χ i (x i)) • wedge χ := by
    let M := (ExteriorAlgebra.ιMulti ℂ f (M := GeneratorSpace n)).toMultilinearMap
    change M (fun i => ∑ χ : AddChar (Pt ⧸ Γ) ℂ,
      (jetLegMultiplier (a i).1 (a i).2
        (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (a i).1, χ)) *
          finiteVolumeBBFCharge (a i).1 χ (x i)) • ψ (a i).1 χ) = _
    rw [M.map_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [M.map_smul_univ, Finset.prod_mul_distrib]
    rfl
  have hRead (χ : Fin f → AddChar (Pt ⧸ Γ) ℂ) :
      (∑ y : Fin f → Pt ⧸ Γ, finite y *
          ∏ i, finiteVolumeJetChargeCharacter (a i).1 (face χ i)
            (infraredTorusImageEquiv Γ (y i, 0))) =
        ∑ x : Fin f → Pt ⧸ Γ, finite x * (gauge x * ∏ i, test χ i (x i)) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [face, test, gauge, finiteVolumeBBFCharge_mul_gauge_eq_lift Γ τ F.unitary,
      Finset.prod_mul_distrib]
  change (∑ χ, ((∑ y : Fin f → Pt ⧸ Γ, finite y *
          ∏ i, finiteVolumeJetChargeCharacter (a i).1 (face χ i)
            (infraredTorusImageEquiv Γ (y i, 0))) * factor χ) • wedge χ) = _
  simp_rw [hRead, hSite, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ring

private theorem sum_range_two_mul {X : Type*} [AddCommMonoid X] (g : ℕ → X) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), g k = ∑ i : Fin n, (g (2 * i) + g (2 * i + 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (2 * i) + g (2 * i + 1))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

/-- Before the slow projection, the phased periodization of a raw kernel that
vanishes in odd degree is the absolute site-word polynomial of its phased
absolute site-word row, read with the site fields of the same grid. -/
theorem GridModes.periodizedSource_eq_absoluteWords {n : ℕ} (F : GridModes n) (j : ℕ) (K : Raw)
    (hodd : ∀ i (a : Fin (2 * i + 3) → JetLeg) x, K (2 * i + 3) a x = 0) :
    letI _sites := F.sites
    let wave (l : JetLeg × (Pt ⧸ F.period)) :=
      finiteVolumeBBFSiteField F.period F.twist (finiteVolumeBBFGridField F.period F.index)
        l.1.1 l.1.2 l.2
    F.periodizedSource j K = ExteriorAlgebra.map (finiteVolumeActiveModeProjection (F.slow j))
      (hmsosSampledShell_absoluteWordPolynomial F.period wave (F.sourceWordRow K)) := by
  let _sites := F.sites
  intro wave
  let Γ := F.period
  let M := Fin 4 × AddChar (Pt ⧸ Γ) ℂ
  let q (a : M) := finiteVolumeBBFGridMomentum Γ F.twist (infraredLabelFlavor a.1, a.2)
  let ψ (a : M) := finiteVolumeBBFGridField Γ F.index a.1 a.2
  let finite (f : ℕ) (w : Fin f → JetLeg × (Pt ⧸ Γ)) :=
    finiteVolumeRelativePeriodization Γ (fun i => F.legBoundaryCharacter (w i).1.1)
      (K f (fun i => (w i).1)) (fun i => (w i).2)
  let gauge (f : ℕ) (w : Fin f → JetLeg × (Pt ⧸ Γ)) :=
    ∏ i, finiteVolumeBBFLegGauge Γ F.twist (w i).1.1 (w i).2
  let T (f : ℕ) : Algebra n := ∑ w : Fin f → JetLeg × (Pt ⧸ Γ),
    (((f.factorial : ℂ)⁻¹) * (finite f w * gauge f w)) •
      ExteriorAlgebra.ιMulti ℂ f (wave ∘ w)
  let row (f : ℕ) (a : Fin f → M) (m : Fin f → JetMultiIndex) :=
    ∑ y : Fin f → Pt ⧸ Γ,
      finiteVolumeRelativePeriodization Γ (fun i => F.legBoundaryCharacter (a i).1)
        (K f (fun i => ((a i).1, m i))) y *
        ∏ i, finiteVolumeJetChargeCharacter (a i).1 (q (a i))
          (infraredTorusImageEquiv Γ (y i, 0))
  have hword (f : ℕ) :
      (∑ a : Fin f → M, (((f.factorial : ℂ)⁻¹ * ∑ m : Fin f → JetMultiIndex,
        row f a m * jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a)) •
          ExteriorAlgebra.ιMulti ℂ f (ψ ∘ a))) = T f := by
    let e : (Fin f → JetLeg) × (Fin f → AddChar (Pt ⧸ Γ) ℂ) ≃
        (Fin f → M) × (Fin f → JetMultiIndex) :=
      { toFun := fun p => (fun i => ((p.1 i).1, p.2 i), fun i => (p.1 i).2)
        invFun := fun p => (fun i => ((p.1 i).1, p.2 i), fun i => (p.1 i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let g (p : (Fin f → M) × (Fin f → JetMultiIndex)) : Algebra n :=
      ((f.factorial : ℂ)⁻¹ * (row f p.1 p.2 *
        jetWordMultiplier (Prod.fst ∘ p.1) p.2 (q ∘ p.1))) •
          ExteriorAlgebra.ιMulti ℂ f (ψ ∘ p.1)
    have h1 : (∑ a : Fin f → M, (((f.factorial : ℂ)⁻¹ * ∑ m : Fin f → JetMultiIndex,
        row f a m * jetWordMultiplier (Prod.fst ∘ a) m (q ∘ a)) •
          ExteriorAlgebra.ιMulti ℂ f (ψ ∘ a))) = ∑ p, g p := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum, Finset.sum_smul]
    have h2 : ∑ p, g p = ∑ p, g (e p) := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    have h3 (ℓ : Fin f → JetLeg) :
        ∑ χ : Fin f → AddChar (Pt ⧸ Γ) ℂ, g (e (ℓ, χ)) =
          ∑ x : Fin f → Pt ⧸ Γ,
            (((f.factorial : ℂ)⁻¹) * (finite f (fun i => (ℓ i, x i)) *
              gauge f (fun i => (ℓ i, x i)))) •
              ExteriorAlgebra.ιMulti ℂ f (wave ∘ (fun i => (ℓ i, x i))) := by
      have hA := F.periodizedRow_word_eq_siteWords ℓ (K f ℓ)
      calc ∑ χ : Fin f → AddChar (Pt ⧸ Γ) ℂ, g (e (ℓ, χ))
          = ((f.factorial : ℂ)⁻¹) • ∑ χ : Fin f → AddChar (Pt ⧸ Γ) ℂ,
              ((∑ y : Fin f → Pt ⧸ Γ,
                finiteVolumeRelativePeriodization Γ (fun i => F.legBoundaryCharacter (ℓ i).1)
                  (K f ℓ) y *
                ∏ i, finiteVolumeJetChargeCharacter (ℓ i).1
                  (finiteVolumeBBFGridMomentum Γ F.twist (infraredLabelFlavor (ℓ i).1, χ i))
                  (infraredTorusImageEquiv Γ (y i, 0))) *
                jetWordMultiplier (Prod.fst ∘ ℓ) (Prod.snd ∘ ℓ)
                  (fun i => finiteVolumeBBFGridMomentum Γ F.twist
                    (infraredLabelFlavor (ℓ i).1, χ i))) •
              ExteriorAlgebra.ιMulti ℂ f
                (fun i => finiteVolumeBBFGridField Γ F.index (ℓ i).1 (χ i)) := by
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro χ _
            rw [smul_smul]
            rfl
        _ = ((f.factorial : ℂ)⁻¹) • ∑ x : Fin f → Pt ⧸ Γ,
              (finite f (fun i => (ℓ i, x i)) * gauge f (fun i => (ℓ i, x i))) •
                ExteriorAlgebra.ιMulti ℂ f (wave ∘ (fun i => (ℓ i, x i))) := by
            exact congrArg _ hA
        _ = _ := by
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro x _
            rw [smul_smul]
    rw [h1, h2, Fintype.sum_prod_type]
    simp_rw [h3]
    let e' : (Fin f → JetLeg) × (Fin f → Pt ⧸ Γ) ≃ (Fin f → JetLeg × (Pt ⧸ Γ)) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).symm
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e' _ _ (fun _ => rfl)
  have hodd' (i : ℕ) : T (2 * i + 1 + 2) = 0 := by
    change T (2 * i + 3) = 0
    apply Finset.sum_eq_zero
    intro w _
    have hz : finite (2 * i + 3) w = 0 := by
      have hK : K (2 * i + 3) (fun l => (w l).1) = fun _ => 0 := funext (hodd i _)
      change finiteVolumeRelativePeriodization Γ _ (K (2 * i + 3) (fun l => (w l).1)) _ = 0
      rw [hK]
      simp only [finiteVolumeRelativePeriodization, mul_zero, tsum_zero]
    rw [hz, zero_mul, mul_zero, zero_smul]
  unfold GridModes.periodizedSource
  dsimp only
  congr 1
  refine (Finset.sum_congr rfl (fun k _ => hword (k + 2))).trans ?_
  rw [sum_range_two_mul (fun k => T (k + 2)) n]
  simp_rw [hodd', add_zero]
  unfold hmsosSampledShell_absoluteWordPolynomial
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rfl

end TiltedIsing.Impl.RG.Packet3

