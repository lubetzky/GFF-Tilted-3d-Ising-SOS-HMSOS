-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTailPeriod
public import TiltedIsing.Impl.RG.TestedMajorantPeriodBounds

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The tested majorant from the uniform Route B recurrence and the three
remaining finite-period bounds. The two estimates may use different thresholds
and constants, which are enlarged before the profile tests. -/
theorem packet9TestedMajorant_of_subwordRecurrence
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {W : GMT20WardTorusParameters} {χ : ReferenceLatticeProfile}
    {T : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {hT : ∀ i, (T i).det ≠ 0}
    {c : Fin 3 → Bool → ℂ} {g : ℂ}
    {D : AdaptedInfraredCutoffData} {u : ℝ}
    (ha : Packet9LatticeTestedTelescope B)
    (hb : Packet9ReferenceTestedTelescope D u W χ T hT c g)
    (hw : ∀ n : ℕ, 3 ≤ n → ∀ ε R S, ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧
      ∀ a : Fin n → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₀ ≤ k →
      let K := ((k:ℕ):ℝ)
      let A := packet9LatticeProfiles a k
      let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
      let E := fun j L => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A -
        packet9ShellScalarAt D u Jp j L
      ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J → K * infraredScale D.shell J < 2 →
      ‖packet9TaylorPairing (fun e => (B.sourceFunctional e).ultraviolet) A‖ ≤ C*K^(2-(n:ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖packet9UVScalarAt D u Jp L‖ ≤ C*K^(2-(n:ℝ)) + η) ∧
      (∀ j < J, ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖E j L‖ ≤
        C * (K * infraredScale D.shell j) ^ (2-(n:ℝ)) * (2:ℝ)^(-(1/128:ℝ)*j) + η))
    (hrec : ∀ m : ℕ, 3 ≤ m + 1 → ∀ ε R S,
      ∃ (k₀ : ℕ+) (C b θ α : ℝ) (κ τ cap : ℕ → ℝ),
        0 ≤ C ∧ 0 ≤ α ∧ α < decay (1 / 4) ∧ (∀ q, 0 ≤ cap q) ∧
        ∀ a : Fin (m + 1) → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
        ∀ k : ℕ+, k₀ ≤ k →
        let K := ((k : ℕ) : ℝ)
        let A := packet9LatticeProfiles a k
        let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
        let X := fun j => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
        ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J → K * infraredScale D.shell J < 2 →
        ∃ run : Packet9RouteBTailReadout D u A Jp X,
          Packet9RouteBSubwordRecurrence run.physical run.reference A J b θ α run.lam C κ τ cap) :
    Packet9TestedMajorant B D u c := by
  have htail := packet9RouteBTailPeriod_of_subwordRecurrence (B := B) (D := D) (u := u) (c := c) hrec
  apply packet9TestedMajorant_of_periodBounds ha hb
  intro n hn ε R S
  obtain ⟨k₁, C₁, hC₁, hbelow⟩ := hw n hn ε R S
  obtain ⟨k₂, C₂, _, habove⟩ := htail n hn ε R S
  refine ⟨max k₁ k₂, max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro a ha k hk K A Jp E J hJ hJ'
  obtain ⟨hk₁, hk₂⟩ := max_le_iff.mp hk
  obtain ⟨hu, hv, hlo⟩ := hbelow a ha k hk₁ J hJ hJ'
  have hK : 0 < K := by
    unfold K
    exact_mod_cast k.pos
  have hs j : 0 < K * infraredScale D.shell j :=
    mul_pos hK (div_pos D.shell.dStar.property (by positivity))
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_, ?_, ?_⟩
  · intro η hη
    filter_upwards [hv η hη] with L hL
    exact hL.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (Real.rpow_nonneg hK.le _)) le_rfl)
  · intro j hj η hη
    filter_upwards [hlo j hj η hη] with L hL
    exact hL.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg (hs j).le _))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) le_rfl)
  · intro l η hη
    filter_upwards [habove a ha k hk₂ J hJ hJ' l η hη] with L hL
    have h₂ : (0 : ℝ) ≤ 2 := by norm_num
    exact hL.trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg h₂ _))
      (Real.rpow_nonneg h₂ _)) le_rfl)

end TiltedIsing.Impl.RG.Weak51
end
