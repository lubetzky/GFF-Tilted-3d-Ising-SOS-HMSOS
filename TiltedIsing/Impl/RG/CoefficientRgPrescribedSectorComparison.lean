-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorDensity
public import TiltedIsing.Impl.RG.CoefficientRgSectorCommonLimit
public import TiltedIsing.Impl.RG.CoefficientRgStatementsLocalLimit
import TiltedIsing.Impl.RG.CoefficientRgSectorCofinal
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import Mathlib.Tactic

/-! # Exact sectors on the selected diagonal tori -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory Filter Topology

/-- The canonical down-set gives a matching in the exact count sector for
every selected diagonal torus (§4.1.1 [`sec:canonical-extension`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgDiagonalSector_nonempty {T : RGTorusShape} (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n Θ₁ Θ₂ := by
  obtain ⟨M, hM⟩ := gammaCompatible_nonempty n Θ₁ Θ₂ (1 / 2) (by
    intro z hz
    have hr : (z : ℝ) * 2 = 1 := by linarith
    have hi : z * 2 = 1 := by exact_mod_cast hr
    omega)
  let N := coefficientRgPhysicalSectorEquiv n Θ₁ Θ₂ hL ⟨M, hM⟩
  refine ⟨N.1, N.2.trans ?_⟩
  funext i
  fin_cases i <;> rfl

/-- The lifted law of the exact count sector on the selected torus
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
@[expose] noncomputable def coefficientRgSelectedDiagonalSectorPlaneMeasure
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (n Θ₁ Θ₂ : ℕ+)
    (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori) : Measure PlaneHoneycombMatching :=
  let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
  let hL := coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag
  coefficientRgDiagonalSectorPlaneMeasure F hβ hξ n Θ₁ Θ₂ T
    (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag) hL
    (coefficientRgDiagonalSector_nonempty n Θ₁ Θ₂ hL)

/-- The exact sector laws on the selected tori automatically satisfy the
one-site marginal field of the compact-weight subsequence argument
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSelectedDiagonalSectorPlaneMeasure_counts
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {n Θ₁ Θ₂ : ℕ+ → ℕ+} {θ₁ θ₂ : ℝ} (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (h : CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (hdiag : ∀ k, (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori) (i : Fin 3) :
    Tendsto (fun k : ℕ+ =>
      (coefficientRgSelectedDiagonalSectorPlaneMeasure F hβ hξ
        (n k) (Θ₁ k) (Θ₂ k) (hdiag k)).real {M | M.val (blackVertex (0, 0)) = i})
      atTop (𝓝 (coefficientRgDensity θ₁ θ₂ i)) :=
  coefficientRgSelectedDiagonalSectorPlaneMeasure_density_limit F hβ hξ h₁ h₂ h hdiag
    (fun k => coefficientRgDiagonalSector_nonempty (n k) (Θ₁ k) (Θ₂ k)
      (coefficientRgSelectedDiagonalTorus_lattice F (n k) (Θ₁ k) (Θ₂ k) (hdiag k)))
    (0, 0) i

/-- A diagonal sequence in the family of tori at one slice, with the
prescribed limiting winds and diverging period (Theorem 5.44 [`thm:fixed-sector-limit`]). -/
structure CoefficientRgSelectedSectorSequence
    (F : RGAdmissible (ℝ × ℝ)) (θ₁ θ₂ : ℝ) where
  period : ℕ+ → ℕ+
  firstWinding : ℕ+ → ℕ+
  secondWinding : ℕ+ → ℕ+
  member : ∀ k, (period k, firstWinding k, secondWinding k) ∈ F.diagonalTori
  cofinal : Tendsto (fun k => (period k : ℕ)) atTop atTop
  windings : CoefficientRgWindingsConverge period firstWinding secondWinding θ₁ θ₂

/-- Positive slopes give a cofinal winding sequence of member
tori. Discard the finite initial segment where rounded windings may be
outside the admissible family (Definition 4.3 [`def:rg-admissible`]; Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSelectedSectorSequence_nonempty_of_containsDiagonalTori
    {F : TemperatureIndexedFamily (ℝ × ℝ)} {K : Set (ℝ × ℝ)}
    (hF : CoefficientRgContainsDiagonalTori F K) :
    ∀ᶠ β : ℝ in atTop, ∀ {θ₁ θ₂ : ℝ}, (θ₁, θ₂) ∈ K →
      0 < θ₁ → 0 < θ₂ → Nonempty (CoefficientRgSelectedSectorSequence (F.slice β) θ₁ θ₂) := by
  filter_upwards [coefficientRgEventuallyDiagonal_of_containsDiagonalTori hF] with β htorus
  intro θ₁ θ₂ hθ h₁ h₂
  obtain ⟨n, Θ₁, Θ₂, hn, hwind₁, hwind₂⟩ := hmsosWindingsConverge_exists θ₁ θ₂ h₁ h₂
  have hcoe : Tendsto (fun k : ℕ+ => (k : ℕ)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact (eventually_ge_atTop k.succPNat).mono fun j hj =>
      (Nat.le_succ k).trans (show k + 1 ≤ (j : ℕ) from hj)
  let n' (k : ℕ+) := n k.val
  let Θ₁' (k : ℕ+) := Θ₁ k.val
  let Θ₂' (k : ℕ+) := Θ₂ k.val
  have hn' : Tendsto (fun k => (n' k : ℕ)) atTop atTop := hn.comp hcoe
  have hw' : CoefficientRgWindingsConverge n' Θ₁' Θ₂' θ₁ θ₂ :=
    ⟨hwind₁.comp hcoe, hwind₂.comp hcoe⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (htorus hθ n' Θ₁' Θ₂' hn' hw')
  let shift (k : ℕ+) := k + k₀
  have hle (k : ℕ+) : k ≤ shift k := by
    change (k : ℕ) ≤ ((k + k₀ : ℕ+) : ℕ)
    rw [PNat.add_coe]
    exact Nat.le_add_right _ _
  have hs : Tendsto shift atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop k).mono fun j hj => hj.trans (hle j)
  refine ⟨⟨n' ∘ shift, Θ₁' ∘ shift, Θ₂' ∘ shift, fun k => hk₀ (shift k) ?_,
    hn'.comp hs, ⟨hw'.1.comp hs, hw'.2.comp hs⟩⟩⟩
  change (k₀ : ℕ) ≤ ((k + k₀ : ℕ+) : ℕ)
  rw [PNat.add_coe]
  exact Nat.le_add_left _ _

/-- The missing analytic inputs of the prescribed-sector comparison on
a single canonical chart. The tuned weights and comparison can depend on
the winding sequence, and the comparison uses the actual count law on
each selected torus (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
structure CoefficientRgPrescribedSectorComparisonInputs
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {θ₁ θ₂ : ℝ} {hξ : (θ₁, θ₂) ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP) : Prop where
  compact : IsCompact U
  tunedComparison : ∀ s : CoefficientRgSelectedSectorSequence F θ₁ θ₂,
    let P (k : ℕ+) := coefficientRgSelectedDiagonalSectorPlaneMeasure F hβ hξ
      (s.period k) (s.firstWinding k) (s.secondWinding k) (s.member k)
    ∃ u : ℕ+ → ℝ × ℝ, (∀ᶠ n in atTop, u n ∈ U) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ v (hv : v ∈ U),
        Tendsto (fun k => u (φ k).succPNat) atTop (𝓝 v) →
          TiltedIsing.ConvergesLocally (fun k : ℕ+ => (P (φ k.natPred).succPNat).map matchingHeight)
            ((data.law v hv).measure.map matchingHeight)
  equalDensity : ∀ v w (hv : v ∈ U) (hw : w ∈ U),
    (∀ i, lozengeOrientationDensity (data.law v hv) i =
      lozengeOrientationDensity (data.law w hw) i) → data.law v hv = data.law w hw
  mixing : ∀ v (hv : v ∈ U), HmsosMixingLozengeLaw (data.law v hv)

/-- The conditional prescribed-sector comparison gives a single mixing
canonical law for all selected sequences at the fixed temperature and
density (Theorem 5.44 [`thm:fixed-sector-limit`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). The exact count witnesses and
their density convergence come from the diagonal geometry. -/
theorem coefficientRgPrescribedSectorLocalLimit_of_comparisonInputs
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {θ₁ θ₂ : ℝ} {hξ : (θ₁, θ₂) ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    {data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP}
    (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (s₀ : CoefficientRgSelectedSectorSequence F θ₁ θ₂)
    (h : CoefficientRgPrescribedSectorComparisonInputs data) :
    ∃ (v : ℝ × ℝ) (hv : v ∈ U),
      (∀ i, lozengeOrientationDensity (data.law v hv) i = coefficientRgDensity θ₁ θ₂ i) ∧
      HmsosMixingLozengeLaw (data.law v hv) ∧
      CoefficientRgPrescribedSectorLocalLimit F hβ θ₁ θ₂ hξ (data.law v hv) := by
  let P (s : CoefficientRgSelectedSectorSequence F θ₁ θ₂) (k : ℕ+) :=
    coefficientRgSelectedDiagonalSectorPlaneMeasure F hβ hξ
      (s.period k) (s.firstWinding k) (s.secondWinding k) (s.member k)
  choose u hu hc using h.tunedComparison
  have hs (s : CoefficientRgSelectedSectorSequence F θ₁ θ₂) :
      CoefficientRgSectorSubsequenceInputs data (u s) (P s) (coefficientRgDensity θ₁ θ₂) :=
    ⟨h.compact, hu s,
      coefficientRgSelectedDiagonalSectorPlaneMeasure_counts F hβ hξ h₁ h₂ s.windings s.member,
      hc s, h.equalDensity, h.mixing⟩
  obtain ⟨v, hv, hd, hmix, hl⟩ := coefficientRgSectorCommonLimit_of_subsequenceInputs s₀ hs
  refine ⟨v, hv, hd, hmix, fun n Θ₁ Θ₂ hdiag hn hΘ => ?_⟩
  let s : CoefficientRgSelectedSectorSequence F θ₁ θ₂ := ⟨n, Θ₁, Θ₂, hdiag, hn, hΘ⟩
  refine ⟨fun k => coefficientRgDiagonalSector_nonempty (n k) (Θ₁ k) (Θ₂ k)
    (coefficientRgSelectedDiagonalTorus_lattice F (n k) (Θ₁ k) (Θ₂ k) (hdiag k)), ?_⟩
  have hheight : (hmsosDiagonalHeightLaw (data.law v hv) : Measure (ℤ × ℤ → ℤ)) =
      (data.law v hv).measure.map matchingHeight := ProbabilityMeasure.toMeasure_map _
  rw [hheight]
  simpa only [P, s, coefficientRgSelectedDiagonalSectorPlaneMeasure,
    coefficientRgDiagonalSectorPlaneMeasure_map_matchingHeight,
    coefficientRgSelectedDiagonalSectorHeightMeasure] using hl s

/-! ## Statement

The sequence carries the selected diagonal tori and the two winding
limits. Its finite law is the count-conditioned measure with the
canonical nonemptiness witness. The conditional comparison uses a
common compact pressure chart, count-conditioned convergence along
convergent tuned weights, equal-density uniqueness, and mixing. The
conclusion chooses one canonical chart member before quantifying over
sequences. The theorem supplies the prescribed-sector local limit and
mixing fields on that law. -/

end TiltedIsing.Impl.RG
