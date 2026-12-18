-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalSector
public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalAnnealedInput
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalCovariance
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalLocality

/-! # Joint diagonal limit with restricted physical kernels -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical InterfaceDiscreteMeasurable

/-- Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
For each fixed admissible window and radius, the finite kernel is eventually
the restricted site law at each physical tiling. Its planar counterpart has
planar output and agrees with it almost surely under the joint law. The
admissible windows may impose extra geometric restrictions that hold
eventually as the radius increases. -/
structure InterfaceJointDiagonalRestrictedKernelInputs {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (margin : ℕ → ℕ)
    (Good : Finset (ℤ × ℤ) → ℕ → Prop)
    (K : (A : Finset (ℤ × ℤ)) → (r : ℕ) →
      Kernel (interfaceKernelLawPatch (margin r) A r → InterfaceKernelLawV) (A → InterfaceKernelLawW))
    (Kt : ℕ → (A : Finset (ℤ × ℤ)) → (r : ℕ) →
      Kernel (interfaceKernelLawPatch (margin r) A r → InterfaceKernelLawV) (A → InterfaceKernelLawW)) :
    Prop where
  goodEventually : ∀ A, ∀ᶠ r in atTop, Good A r
  goodWindow : ∀ A r, Good A r → interfaceKernelLawGood A r
  planarMarkov : ∀ A r, IsMarkovKernel (K A r)
  finiteMarkov : ∀ n A r, IsMarkovKernel (Kt n A r)
  finiteRestricted : ∀ A r, Good A r → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ (n.succPNat : ℕ))
      (M : RootingVolumeTorusTiling n.succPNat (Θ n.succPNat).1 (Θ n.succPNat).2),
      let m := n.succPNat
      let enl := interfaceWitnessEnlargement U β M
      let T := A.image (fun x => quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x))
      Kt n A r ((interfaceKernelLawPatch (margin r) A r).restrict (interfaceJointBaseField M)) =
        (interfaceRestrictedMeasure U β hn M enl (flatTorusProjection m (Θ m).1 (Θ m).2 0) r T).map
          (fun G => interfaceKernelLawPhysicalSites enl G A)
  kernelLift : ∀ A r, Good A r → ∀ᶠ n : ℕ in atTop,
    ∀ᵐ p ∂(interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat : Measure InterfaceJointLimitConfiguration),
      Kt n A r ((interfaceKernelLawPatch (margin r) A r).restrict p.2) =
        K A r ((interfaceKernelLawPatch (margin r) A r).restrict p.2)
  planar : ∀ A r, Good A r → ∀ b, ∀ᵐ s ∂(K A r b), ∀ x : A, interfaceKernelLawPlanar (s x)

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
On a compact positive slope range and at large inverse temperature, the
witness tail furnishes the annealed-locality and covariance estimates with
a shared decaying error. The actual sector cylinder limit and its mixing
furnish the base inputs. The restricted-kernel bundle gives the exact
finite law, planar outputs and eventual finite-to-planar agreement. The
actual joint laws supply stationarity and the limiting horizontal-face
density. The conclusion is for each admissible winding approximation.
-/
theorem interfaceJointDiagonalLimit_of_sector_and_restrictedKernel {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (S : Set (ℝ × ℝ)) (hS : CompactPositiveSlopes S)
    (htail : InterfaceActualInteractingWitnessTailStatement) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ → S ∈ 𝓝 (θ₁, θ₂) →
      ∀ (L : StationaryErgodicLozengeLaw),
      InterfaceSectorOrientationConvergence U β θ₁ θ₂ L → HmsosMixingLozengeLaw L →
      ∀ (Θ : ℕ+ → ℕ+ × ℕ+), TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
      ∀ (margin : ℕ → ℕ) (Good : Finset (ℤ × ℤ) → ℕ → Prop)
        (K : (A : Finset (ℤ × ℤ)) → (r : ℕ) →
          Kernel (interfaceKernelLawPatch (margin r) A r → InterfaceKernelLawV) (A → InterfaceKernelLawW))
        (Kt : ℕ → (A : Finset (ℤ × ℤ)) → (r : ℕ) →
          Kernel (interfaceKernelLawPatch (margin r) A r → InterfaceKernelLawV) (A → InterfaceKernelLawW)),
      InterfaceJointDiagonalRestrictedKernelInputs U β θ₁ θ₂ Θ margin Good K Kt →
      InterfaceJointDiagonalLimitStatement (interfaceJointLaw U β θ₁ θ₂ Θ) := by
  obtain ⟨a, βa, ha, hβa, hann⟩ :=
    interfaceJointLaw_annealedLocality_of_actualWitnessTail_and_restrictedKernel U S hS htail
  obtain ⟨c, βc, hc, hcov⟩ := interfaceJointLaw_conditionalCovariance_le_of_locality U S hS
    (interfaceConditionalLocality_of_actualWitnessTail htail)
  obtain ⟨βb, hbase⟩ := interfaceJointDiagonal_base_of_sectorConvergence U
  obtain ⟨βs, hstat⟩ := interfaceJointLaw_stationarity_largeBeta U
  obtain ⟨βf, hface⟩ := interfaceJointLaw_horizontalFace_tendsto_largeBeta U
  let β₀ := max βa (max βc (max βb (max βs βf)))
  refine ⟨β₀, hβa.trans_le (le_max_left _ _), ?_⟩
  intro β hβ θ₁ θ₂ hθ₁ hθ₂ hSnhds L hsector hmix Θ hΘ margin Good K Kt inputs
  have ⟨hba, hbc, hbb, hbs, hbf⟩ :
      βa ≤ β ∧ βc ≤ β ∧ βb ≤ β ∧ βs ≤ β ∧ βf ≤ β := by
    simpa only [β₀, max_le_iff] using hβ
  have hβpos := hβa.trans_le hba
  obtain ⟨Ca, hCa, hann⟩ := hann β hba
  obtain ⟨Cc, hCc, hcov⟩ := hcov β hbc
  obtain ⟨hbasemix, hbaseconv⟩ := hbase β hbb θ₁ θ₂ L hsector hmix
  have hslopes : ∀ᶠ n : ℕ in atTop,
      ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
       (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ S :=
    ((tendsto_pnat_atTop_iff _).mp (hΘ.1.prodMk_nhds hΘ.2)).eventually hSnhds
  let error (d : ℝ) (r : ℕ) :=
    Real.exp (-(d * Real.rpow β (3 / 10) * r / 3)) +
      Real.exp (-(d * historyRadius β * r / 3))
  have herror (d : ℝ) (hd : 0 < d) : Tendsto (error d) atTop (𝓝 0) := by
    have hR : 0 < historyRadius β := by
      unfold historyRadius
      exact_mod_cast Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hβpos _)
    have hpow : 0 < Real.rpow β (3 / 10) := Real.rpow_pos_of_pos hβpos _
    convert interfaceJointDiagonal_errorTendsto_of_pos
      (show 0 < d * Real.rpow β (3 / 10) / 3 from by positivity)
      (show 0 < d * historyRadius β / 3 from by positivity) using 1
    ext r
    dsimp only [error]
    rw [mul_div_right_comm (d * Real.rpow β (3 / 10)) (r : ℝ),
      mul_div_right_comm (d * historyRadius β) (r : ℝ)]
  let P (n : ℕ) : Measure InterfaceJointLimitConfiguration :=
    interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
  let : ∀ n, IsProbabilityMeasure (P n) := fun n =>
    (interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat).property
  let : ∀ A r, IsMarkovKernel (K A r) := inputs.planarMarkov
  let ν := interfaceSectorBaseProbability L
  let F : Set InterfaceKernelLawV := {b | b = 2}
  have hface' := (tendsto_pnat_atTop_iff _).mp (hface β hbf θ₁ θ₂ hθ₁ hθ₂ Θ hΘ)
  apply interfaceJointDiagonalLimit_of_jointDiagonalLimitStatement
  refine jointDiagonal_of_annealedLocality_of_kernelLaw P
    (fun n => hstat β hbs θ₁ θ₂ Θ n.succPNat) ν
    (fun C η => (tendsto_pnat_atTop_iff _).mp (hbaseconv Θ hΘ C η))
    hbasemix Good inputs.goodEventually
    (fun A r => interfaceKernelLawPatch (margin r) A r) K Kt Ca Cc
    (fun r => error a r + error c r) (by simpa using (herror a ha).add (herror c hc))
    ?_ inputs.kernelLift ?_ interfaceKernelLawPlanar inputs.planar
    F (physicalFaceDensities θ₁ θ₂ 2) (physicalFaceDensities_pos hθ₁ hθ₂ 2) hface'
  · intro A r hg η hη
    filter_upwards [hann θ₁ θ₂ Θ hslopes (margin r) A r (inputs.goodWindow A r hg)
      (fun n => Kt n A r) (fun n => inputs.finiteMarkov n A r) (inputs.finiteRestricted A r hg)]
      with n hn
    refine hn.trans ((mul_le_mul_of_nonneg_left
      (show error a r ≤ error a r + error c r from
        le_add_of_nonneg_right (by positivity)) (by positivity : 0 ≤ Ca * (A.card : ℝ))).trans
      (le_add_of_nonneg_right hη.le))
  · intro f h r g hsep η hη
    filter_upwards [hcov θ₁ θ₂ Θ hslopes f h r g hsep] with n hn
    have hnonneg : 0 ≤ Cc * f.bound * h.bound * (f.window.card : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCc.le f.bound_nonneg) h.bound_nonneg) (by positivity)
    refine hn.trans ((mul_le_mul_of_nonneg_left
      (show error c r ≤ error a r + error c r from
        le_add_of_nonneg_left (by positivity)) hnonneg).trans (le_add_of_nonneg_right hη.le))

end TiltedIsing.Impl.Transfer
