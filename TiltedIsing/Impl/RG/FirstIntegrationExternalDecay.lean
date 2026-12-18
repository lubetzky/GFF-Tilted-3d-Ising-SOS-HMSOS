-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalSymbolJets
import Mathlib.Tactic

/-! # Decay of the actual ordinary and interior external kernels

Step 1 of the proof of Proposition 5.12 [`st:first-external`]. Both physical symbols are handled by a single uniformly
bounded profile family; the black profile is proved from μ, not assumed.
-/

public section
open Classical MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The ordinary (`j=0`) or interior-black (`j=1`) external symbol in
one Fermi chart, Step 1 of the proof of Proposition 5.12 [`st:first-external`]. -/
@[expose] noncomputable def firstIntegrationExternalChartSymbol
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ)
    (p : ℝ × ℝ) (j : Fin 2) (k : ℝ × ℝ) : ℂ :=
  (kasteleynSymbol w k)^(j : ℕ) * firstIntegrationRescaledSymbol ζ d 0 p k

/-- Both actual external symbols have stretched-exponential decay and
weighted ℓ¹ cost `C d^j`, uniformly in `d`. No bound for μζ is a premise. -/
theorem firstIntegrationExternalChart_bounds
    (w : LiquidHoneycombWeights) {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ p : ℝ × ℝ, kasteleynSymbol w p = 0 → ∀ (j : Fin 2) (a : ℝ),
      a ≤ c*Real.sqrt d/2 →
      let k := fun x : ℤ × ℤ => shellInverseFourierInterpolation
        (firstIntegrationExternalChartSymbol w ζ d p j) (x.1,x.2)
      (∀ x, ‖k x‖ ≤ C*d^((j : ℕ)+2)*
        Real.exp (-c*Real.sqrt (d*momentumNorm (x.1,x.2)))) ∧
      Summable (fun x => firstIntegrationSpatialWeight a x*‖k x‖) ∧
      firstIntegrationExternalWeightedL1 a k ≤ C*d^(j : ℕ) := by
  let I := {d : ℝ // 0 < d ∧ d ≤ 1} × {p : ℝ × ℝ // kasteleynSymbol w p = 0} × Fin 2
  let f : I → ℝ × ℝ → ℂ := fun i =>
    if i.2.2 = 0 then ζ else firstIntegrationBlackExternalProfile w ζ i.2.1.1 i.1.1
  obtain ⟨hsm,A,B,hA,hB,hjet⟩ := hζ
  obtain ⟨E,R,hE,hR,hblack⟩ := firstIntegrationBlackExternalProfile_uniform_jets w
    ⟨hsm,A,B,hA,hB,hjet⟩ hs
  have hfs (i : I) : ContDiff ℝ ∞ (f i) := by
    dsimp [f]
    split
    · exact hsm
    · exact firstIntegrationBlackExternalProfile_contDiff w hsm _ _
  have hss (i : I) : Function.support (f i) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := by
    dsimp [f]
    split
    · exact hs
    · exact firstIntegrationBlackExternalProfile_support w hs _ _
  have hjs (i : I) (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial (f i) (a,b) q‖ ≤
        max A E*(max B R)^(a+b)*(Nat.factorial (a+b) : ℝ)^2 := by
    dsimp only [f]
    split
    · exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm.contDiffOn q
        (Set.mem_univ q) a b).trans ((hjet (a+b) q).trans (by gcongr <;> exact le_max_left _ _))
    · exact (hblack i.2.1.1 i.2.1.2 i.1.1 i.1.2.1 i.1.2.2 q a b).trans
        (by gcongr <;> exact le_max_right _ _)
  obtain ⟨C,c,hC,hc,hbound⟩ := firstIntegrationExternalProfile_bounds f hfs hss
    (lt_of_lt_of_le hA (le_max_left _ _)) (lt_of_lt_of_le hB (le_max_left _ _)) hjs
  refine ⟨C,c,hC,hc,?_⟩
  intro d hd hd₁ p hp j a ha
  let i : I := (⟨d,hd,hd₁⟩,⟨p,hp⟩,j)
  have he : firstIntegrationExternalChartSymbol w ζ d p j =
      firstIntegrationRescaledSymbol (f i) d (j : ℕ) p := by
    fin_cases j
    · funext k
      change (kasteleynSymbol w k)^0 * firstIntegrationRescaledSymbol ζ d 0 p k = _
      simp [f,i]
    · funext k
      change (kasteleynSymbol w k)^1 * firstIntegrationRescaledSymbol ζ d 0 p k = _
      simpa [f,i] using congrFun (firstIntegrationBlackExternalProfile_rescaled w ζ p d hd).symm k
  rw [he]
  exact hbound i d hd hd₁ (j : ℕ) p a ha

end TiltedIsing.Impl.RG
