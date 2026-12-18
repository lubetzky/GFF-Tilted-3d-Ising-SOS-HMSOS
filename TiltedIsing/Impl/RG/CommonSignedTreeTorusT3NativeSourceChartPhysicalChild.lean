-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartChildReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAbsoluteInput

/-! # Physical sourced coefficients on the common site-word index -/

public section

open Classical

namespace TiltedIsing.Impl.RG

open Transfer Weak51

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem finiteVolumeBBFAbsoluteWordEmbedding_exists_of_even
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (p : FiniteVolumeBBFSiteWordIndex Γ d)
    (hp : Even (p.1.val + 2)) :
    ∃ q, finiteVolumeBBFAbsoluteWordEmbedding Γ d q = p := by
  rcases p with ⟨⟨n, hn⟩, z⟩
  change Even (n + 2) at hp
  obtain ⟨k, hk⟩ := hp
  have hl : n = 2 * (k - 1) := by omega
  subst n
  let l : Fin d := ⟨k - 1, by omega⟩
  let y := finiteVolumeBBFSiteWordCoordinates Γ (2 * (k - 1)) z
  let q : HmsosSampledShellAbsoluteWord Γ d := ⟨l, y ∘ Fin.cast (by dsimp [l]; omega)⟩
  refine ⟨q, ?_⟩
  change (⟨(⟨2 * (k - 1), hn⟩ : Fin (2 * d)),
    (finiteVolumeBBFSiteWordCoordinates Γ (2 * (k - 1))).symm
      ((y ∘ Fin.cast _) ∘ Fin.cast _)⟩ : FiniteVolumeBBFSiteWordIndex Γ d) = _
  apply congrArg (Sigma.mk (⟨2 * (k - 1), hn⟩ : Fin (2 * d)))
  apply (finiteVolumeBBFSiteWordCoordinates Γ (2 * (k - 1))).injective
  rw [Equiv.apply_symm_apply]
  funext j
  apply congrArg y
  apply Fin.ext
  rfl

namespace Packet3

open Transfer Weak51

/-- Decoding the gauged periodized source child gives the physical absolute
word row on the common index, including its zero extension in odd degree. -/
theorem GridModes.sourcedChild_siteWordCoefficient_eq_extend
    {d m : ℕ} (F : GridModes d) (K : Raw)
    (e : Fin m → Q[F.period]) (κ ρ s : ℝ) (u : SourcedJetChart F.period)
    (hodd : ∀ n (a : Fin (2 * n + 3) → JetLeg) x, K (2 * n + 3) a x = 0) :
    letI := F.sites
    let χ := canonicalLegCharacter F.twist
    let P := planarSourcedPeriodization F.period
      (fun _ b j => (χ (b j)).compAddMonoidHom F.period.subtype) (fun n => K (n + 2))
    (sourcedJetChartDecode F.period e 2 κ ρ s u =
      fun n a x => (∏ j, χ (a j) (infraredTorusImageEquiv F.period (x j, 0))) * P n a x) →
    SourcedBBFChild.siteWordCoefficient F.twist κ ρ s (.sourced m e u) =
      Function.extend (finiteVolumeBBFAbsoluteWordEmbedding F.period d) (F.sourceWordRow K) 0 := by
  let _ := F.sites
  intro χ P hu
  funext p
  by_cases hp : Even (p.1.val + 2)
  · obtain ⟨q, rfl⟩ := finiteVolumeBBFAbsoluteWordEmbedding_exists_of_even F.period p hp
    rw [(finiteVolumeBBFAbsoluteWordEmbedding F.period d).injective.extend_apply]
    have hq := F.sourceWordRow_eq_planarSourcedPeriodization K q
    dsimp only at hq
    rw [hq, SourcedBBFChild.siteWordCoefficient, hu]
    let n := 2 * q.1.val
    let v : Fin (n + 2) → JetLeg × Q[F.period] := q.2 ∘ Fin.cast (by dsimp [n]; omega)
    let E := finiteVolumeBBFSiteWordCoordinates F.period n
    change (((n + 2).factorial : ℂ)⁻¹) *
      ((∏ j, χ ((E (E.symm v) j).1)
          (infraredTorusImageEquiv F.period ((E (E.symm v) j).2, 0))) *
        P n (fun j => (E (E.symm v) j).1) (fun j => (E (E.symm v) j).2)) = _
    rw [E.apply_symm_apply v]
    rfl
  · rw [finiteVolumeBBFAbsoluteWord_extend_odd_eq_zero F.period (F.sourceWordRow K) p hp,
      SourcedBBFChild.siteWordCoefficient, hu]
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hp
    have hP (n : ℕ) (hn : n + 2 = 2 * k + 1)
        (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[F.period]) : P n α x = 0 := by
      have hz : ∀ y, K (n + 2) α y = 0 := by
        have hl : n = 2 * (k - 1) + 1 := by omega
        subst n
        simpa only [Nat.add_assoc] using hodd (k - 1) α
      simp [P, planarSourcedPeriodization, finiteVolumeRelativePeriodization, hz]
    change _ * (_ * P p.1.val _ _) = 0
    rw [hP _ hk, mul_zero, mul_zero]

end Packet3

end TiltedIsing.Impl.RG
