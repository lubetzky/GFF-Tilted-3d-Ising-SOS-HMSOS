-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellTreeImages
public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import Mathlib.Tactic

/-! # A common line budget for both lifted classes of a marked shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Each weighted planar line is one entry of the positive image sum
for its quotient displacement. This uses the same jet labels and
normalization in both charts, even when the corresponding signed
torus line vanishes (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_latticeLine_le_imageEnvelope
    (Γ : AddSubgroup (ℤ × ℤ)) (D : AdaptedInfraredCutoffData)
    (k : ℕ) (c c₁ cΓ cGram : ℝ) (hcGram : 0 < cGram)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k c c₁ cΓ g)
    (l m : JetLeg) (x : ℤ × ℤ) :
    let s := infraredScale D.shell k
    let G (z : ℤ × ℤ) := τ (infraredLabelFlavor l.1) z *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, z) (m, 0)
    ‖G x‖ * jetKernelOneStepLineWeight c s x ≤
      hmsosSampledShell_unitImageEnvelope Γ g s cGram c l m (x : Q[Γ]) := by
  intro s G
  let e := infraredTorusImageEquiv Γ
  let p := e.symm x
  have he : e p = x := e.apply_symm_apply x
  have hp : p.1 = (x : Q[Γ]) := by
    have h := infraredTorusImageEquiv_quotient Γ p.1 p.2
    change ((e p : ℤ × ℤ) : Q[Γ]) = p.1 at h
    rw [he] at h
    exact h.symm
  let W (z : ℤ × ℤ) := ‖G z‖ * jetKernelOneStepLineWeight c s z
  have hW : Summable W :=
    (hmsosSampledShell_latticeLine_mass_le D k c c₁ cΓ cGram hcGram τ hτ g hg l m).1
  let F (γ : Γ) := W (e ((x : Q[Γ]), γ))
  have hF : Summable F := hW.comp_injective (fun _ _ h => congrArg Prod.snd (e.injective h))
  have hFx : F p.2 = W x := by
    dsimp only [F]
    rw [← hp, show (p.1, p.2) = p from rfl, he]
  rw [hmsosSampledShell_unitImageEnvelope_eq_tsum Γ D k c cGram hcGram τ hτ g l m]
  change W x ≤ ∑' γ, F γ
  rw [← hFx]
  exact hF.le_tsum p.2 (fun γ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

/-- Choose one cap for the integrated and pointwise line masses on both
charts. Its geometric inputs precede the chart, twist, torus and shell.
The same cap applies to any common reserve no larger than the chosen
exponent. In particular it can be used for the short-lift determinant
row and the nonzero source-image row together (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_commonLineBudget_of_shellBounds
    (κ Lmax b cstar : ℝ) (hκ : 0 < κ) (hInv : 1 ≤ Lmax) (hb : 0 < b) (hcstar : 0 < cstar) :
    ∃ A a : ℝ, 1 ≤ A ∧ 0 < a ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram w : ℝ), 0 < cGram → 0 ≤ w → w ≤ a →
        ∀ (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cstar ≤ N * infraredScale D.shell k →
          let s := infraredScale D.shell k
          let Λ := A * (c₁ / cGram)
          let E := hmsosSampledShell_unitImageEnvelope Γ g s cGram w
          let G (l m : JetLeg) (z : ℤ × ℤ) := τ (infraredLabelFlavor l.1) z *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, z) (m, 0)
          c₁ / cGram ≤ Λ ∧ SourceRGShellBounds D k w c₁ cΓ g ∧
          (∀ l m q, E l m q ≤ Λ) ∧
          ∀ l m z, ‖G l m z‖ * jetKernelOneStepLineWeight w s z ≤ Λ := by
  obtain ⟨A, a, _, ha, hpoint⟩ :=
    hmsosSampledShell_unitImageEnvelope_pointwise_le κ Lmax b cstar hκ hInv hb hcstar
  refine ⟨max 1 A, min a κ, le_max_left _ _, lt_min ha hκ, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram w hGram hw hw' g hm hg hstop s Λ E G
  obtain ⟨S⟩ := hg.1.2
  have hc₁ : 0 ≤ c₁ := S.line_pos.le
  have hwκ : w ≤ κ := hw'.trans (min_le_right _ _)
  have hw₀ : SourceRGShellBounds D k w c₁ cΓ g :=
    lastMode_sourceShellBounds_weakenWeight hw hwκ hg
  have hΛ : c₁ / cGram ≤ Λ := le_mul_of_one_le_left (div_nonneg hc₁ hGram.le) (le_max_left _ _)
  have hE (l m : JetLeg) (q : Q[Γ]) : E l m q ≤ Λ := by
    have h := hpoint D hD Γ P N hN hshape k c₁ cΓ cGram w hGram
      (hw'.trans (min_le_left _ _)) g hm hg hstop 0 le_rfl ha.le l m q
    have h' : E l m q ≤ A * (c₁ / cGram) := by
      simpa only [finiteVolumeJetBBFLineWeight, zero_mul, Real.exp_zero, mul_one, E, s] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hc₁ hGram.le))
  refine ⟨hΛ, hw₀, hE, ?_⟩
  intro l m x
  exact (hmsosSampledShell_latticeLine_le_imageEnvelope Γ D k w c₁ cΓ cGram hGram
    τ hτ g hw₀ l m x).trans (hE l m _)

/-- The residual and nonprincipal source-image terms use a single
degree-independent line cap. Spend `w + c` on an absolute planar
line, and `c` inside the image sum with `w` on its quotient. Restricting
`w + c` to the common reserve controls both terms at the same
shell (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_commonWindingLineBudget_of_shellBounds
    (κ Lmax b cstar : ℝ) (hκ : 0 < κ) (hInv : 1 ≤ Lmax) (hb : 0 < b) (hcstar : 0 < cstar) :
    ∃ A a : ℝ, 1 ≤ A ∧ 0 < a ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram w c : ℝ), 0 < cGram → 0 ≤ w → 0 ≤ c → w + c ≤ a →
        ∀ (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cstar ≤ N * infraredScale D.shell k →
          let s := infraredScale D.shell k
          let Λ := A * (c₁ / cGram)
          let G (l m : JetLeg) (z : ℤ × ℤ) := τ (infraredLabelFlavor l.1) z *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, z) (m, 0)
          c₁ / cGram ≤ Λ ∧
          SourceRGShellBounds D k w c₁ cΓ g ∧
          SourceRGShellBounds D k c c₁ cΓ g ∧
          SourceRGShellBounds D k (w + c) c₁ cΓ g ∧
          (∀ l m z, ‖G l m z‖ * jetKernelOneStepLineWeight (w + c) s z ≤ Λ) ∧
          ∀ l m q, hmsosSampledShell_unitImageEnvelope Γ g s cGram c l m q *
            finiteVolumeJetBBFLineWeight Γ w s q ≤ Λ := by
  obtain ⟨A₀, a₀, hA₀, ha₀, hplanar⟩ :=
    hmsosSampledShell_commonLineBudget_of_shellBounds κ Lmax b cstar hκ hInv hb hcstar
  obtain ⟨A₁, a₁, _, ha₁, himage⟩ :=
    hmsosSampledShell_unitImageEnvelope_pointwise_le κ Lmax b cstar hκ hInv hb hcstar
  let A := max A₀ A₁
  let a := min a₀ a₁
  refine ⟨A, a, hA₀.trans (le_max_left _ _), lt_min ha₀ ha₁, ?_⟩
  intro D hD Γ finQ P N hN hperiod τ hτ k c₁ cΓ cGram w c hGram hw hc hsum g hm hg hstop s Λ G
  obtain ⟨S⟩ := hg.1.2
  have hratio : 0 ≤ c₁ / cGram := div_nonneg S.line_pos.le hGram.le
  have hcap₀ : A₀ * (c₁ / cGram) ≤ Λ := mul_le_mul_of_nonneg_right (le_max_left _ _) hratio
  have hcap₁ : A₁ * (c₁ / cGram) ≤ Λ := mul_le_mul_of_nonneg_right (le_max_right _ _) hratio
  obtain ⟨hΛ, hwide, _, hpoint⟩ := hplanar D hD Γ P N hN hperiod τ hτ k c₁ cΓ cGram (w + c)
    hGram (add_nonneg hw hc) (hsum.trans (min_le_left _ _)) g hm hg hstop
  have hw' : w ≤ w + c := le_add_of_nonneg_right hc
  have hc' : c ≤ w + c := le_add_of_nonneg_left hw
  refine ⟨hΛ.trans hcap₀, lastMode_sourceShellBounds_weakenWeight hw hw' hwide,
    lastMode_sourceShellBounds_weakenWeight hc hc' hwide, hwide, ?_, ?_⟩
  · intro l m z
    exact (hpoint l m z).trans hcap₀
  · intro l m q
    have hs := hsum.trans (min_le_right a₀ a₁)
    exact (himage D hD Γ P N hN hperiod k c₁ cΓ cGram c hGram (hc'.trans hs)
      g hm hg hstop w hw (hw'.trans hs) l m q).trans hcap₁

set_option backward.isDefEq.respectTransparency false in
/-- On the sampled stop, use its signed quotient Gram vectors and
normalization for both the principal planar lift and the image
envelope. The pointwise line budget is uniform in the physical torus
and its unit character, and the lower stop floor supplies it at every
earlier shell (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_physicalWindingBudget_of_sampledF54
    (κ H I cstar : ℝ) (hκ : 0 < κ) (hH : 0 < H) (hI : 1 ≤ I) (hcstar : 0 < cstar) :
    ∃ A a : ℝ, 1 ≤ A ∧ 0 < a ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (g : SourceRGNormalizedShells) (ζ : ℕ → ℂ) (C : JetFlowConstants) (cPlanar : ℝ),
        0 < C.cΓ →
        LastModeSampledF54ShellBudget D g ζ H cstar C →
        (∀ j, SourceRGShellBounds D j κ C.c₁ cPlanar (g j)) →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ J : ℕ, cstar ≤ (T.scale : ℝ) * infraredScale D.shell J →
      ∀ k ≤ J, ∀ w c : ℝ, 0 ≤ w → 0 ≤ c → w + c ≤ a → w ≤ C.κ / 2 →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let s := infraredScale D.shell k
      let Λ := A * (C.c₁ / C.cΓ)
      let P := finiteVolumeJetBBFUnitPairing Γ τ (g k) s (C.cΓ * s)
      let G := finiteVolumeBBFLiftedUnitPairing D τ (g k) s C.cΓ
      let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ))
      C.c₁ / C.cΓ ≤ Λ ∧
      SourceRGShellBounds D k w C.c₁ cPlanar (g k) ∧
      SourceRGShellBounds D k c C.c₁ cPlanar (g k) ∧
      SourceRGShellBounds D k (w + c) C.c₁ cPlanar (g k) ∧
      (∀ l m z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (w + c) s z ≤ Λ) ∧
      (∀ l m q, hmsosSampledShell_unitImageEnvelope Γ (g k) s C.cΓ c l m q *
        finiteVolumeJetBBFLineWeight Γ w s q ≤ Λ) ∧
      (∀ l m, (∑' z, ‖P (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ w s z) ≤ Λ / s ^ 2) ∧
      ∃ X Y : JetLeg × Q[Γ] → E,
        (∀ l m, P l m = ⟪X l, Y m⟫_ℂ) ∧ (∀ l, ‖X l‖ ≤ 1) ∧ (∀ m, ‖Y m‖ ≤ 1) := by
  let b := (4 * H)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  obtain ⟨A, a, hA, ha, hmarked⟩ :=
    hmsosSampledShell_commonWindingLineBudget_of_shellBounds κ I b cstar hκ hI hb hcstar
  refine ⟨A, a, hA, ha, ?_⟩
  intro D hD g ζ C cPlanar hGram hF54 hg T hT θ hθ J hJ k hk w c hw hc hwc hhalf Γ τ s Λ P G E
  obtain ⟨hm, _, _, htorus, hgram⟩ := hF54.2.2 T hT θ hθ J hJ k hk
  have hN : 0 < (T.scale : ℝ) := by positivity
  have hstop : cstar ≤ (T.scale : ℝ) * s :=
    hJ.trans (mul_le_mul_of_nonneg_left (jetKernelOneStep_scale_antitone D.shell hk) hN.le)
  have hτ (v : Fin 2) (z : ℤ × ℤ) : ‖τ v z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ v z
  obtain ⟨hΛ, hgW, hgC, hgWide, hpoint, himage⟩ :=
    hmarked D hD Γ (lastMode_shellPeriodBasis T) (T.scale : ℝ) hN
      (lastMode_shellPeriodBasis_lower T hH hT) τ hτ k C.c₁ cPlanar C.cΓ w c hGram hw hc hwc
      (g k) hm (hg k) hstop
  refine ⟨hΛ, hgW, hgC, hgWide, ?_, himage, ?_, hgram⟩
  · intro l m z
    simpa only [G, finiteVolumeBBFLiftedUnitPairing, sub_zero] using hpoint l m z
  · intro l m
    refine le_trans ?_ ((htorus l m).trans (div_le_div_of_nonneg_right hΛ (sq_nonneg s)))
    simp only [tsum_fintype]
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hhalf (Real.sqrt_nonneg _))) (norm_nonneg _)

end TiltedIsing.Impl.Transfer

end
