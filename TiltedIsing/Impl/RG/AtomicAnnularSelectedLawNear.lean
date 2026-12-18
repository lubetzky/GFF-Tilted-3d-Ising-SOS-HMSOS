-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteCutoffDecomposition
import Mathlib.Tactic

/-! # Annular comparison from near-zero selected-law suppliers

The three finite-cutoff components need only hold eventually as the complex cutoff coupling
approaches zero. The comparison supplies a positive coupling ball, and the proof selects a
coupling in the intersection of that ball with the eventual component set.
-/

@[expose] public section

open Filter
open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- Assemble the annular comparison on the selected stopped law when one fixed transport
parameter and the three typed finite-cutoff components are available eventually near zero
coupling. The lattice telescope, reference telescope, and tested majorant retain their owners
from the all-coupling assembly.
-/
theorem packet10AtomicAnnularOn_of_selectedLawFiniteCutoffNear
    (I : ∀ F : Family, ∀ hF : Admissible F,
      Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hFiniteCutoffNear : ∀ F hF, Packet8AtomicEventuallyOn (I F hF)
      (fun A _ =>
        let ν := ((I F hF).pressureChart _ A.stopped _ _ _ _).data.law
          A.point.val A.point.property
        ∃ (B₀ : HmsosCanonicalAnalyticBulkResponse)
          (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
          (hShell : ∀ E j,
            (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
          ∃ (G : GMT20WardTorusParameters) (w δ : ℝ) (χ : ReferenceLatticeProfile)
            (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
            (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (V₀ : ℝ),
            ReferenceLatticeWardHasGaussianWidth G w ∧ 0 < δ ∧ δ ≤ w ∧
            IsCompact K ∧ (∀ S ∈ K, referenceLatticeVolume S = 1) ∧
            S₀ ∈ K ∧ 1 ≤ V₀ ∧
            ∃ hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0,
              ∃ (D : AdaptedInfraredCutoffData) (u : ℝ)
                (c : Fin 3 → Bool → ℂ),
                ∀ᶠ g : ℂ in 𝓝 (0 : ℂ),
                  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
                  Packet9LatticeTestedTelescope B ∧
                  Packet9ReferenceTestedTelescope D u G χ
                    (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g ∧
                  Packet9TestedMajorant B D u c)) :
    Packet10AtomicAnnularOn I := by
  intro F hF
  let P := I F hF
  obtain ⟨βC, hβC⟩ := Filter.eventually_atTop.1 (hFiniteCutoffNear F hF)
  let β₉ := max βC (packet8_stoppedReference_of_packet5On P).base
  have hβC₉ : βC ≤ β₉ := le_max_left _ _
  have hbase : (packet8_stoppedReference_of_packet5On P).base ≤ β₉ := le_max_right _ _
  refine ⟨β₉, ?_⟩
  change ∀ β (hβ : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn β₉).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
    let ν := ((packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn β₉).select β hβ hb x y hx).val
    ∃ B : CoefficientRgBulkSourceResponseData ν, Packet9AnnularLargeScaleComparisonInput ν B
  have hNearAt := hβC β₉ hβC₉ hbase
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₉ hβ hb hx
  let ν := ((P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property)
  obtain ⟨B₀, hUV, hShell, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK, hvol,
      hS₀, hV₀, hB₀, D, u, c, hEventually⟩ := hNearAt β hβ hb x y hx
  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
  have hP213 := packet9_largeScaleComparison_of_finiteCutoffSignedDensity ν B G
    hG hδ hw χ K hK hvol
  obtain ⟨ε, hε, hAt⟩ := hP213
  have hBall : ∀ᶠ g : ℂ in 𝓝 (0 : ℂ), g ∈ Metric.ball 0 ε :=
    Metric.ball_mem_nhds 0 hε
  obtain ⟨g, hgNear, hgBall⟩ := (hEventually.and hBall).exists
  have hComponents :
      Packet9LatticeTestedTelescope B ∧
        Packet9ReferenceTestedTelescope D u G χ
          (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g ∧
        Packet9TestedMajorant B D u c := by
    simpa [B] using hgNear
  have hFinite : Packet9FiniteCutoffSignedDensity ν B G χ
      (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g :=
    packet9FiniteCutoffSignedDensity_of_testedComponents
      B D u G χ (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g hComponents
  have hLarge := hAt (fun _ => S₀) (fun _ => hS₀) (fun _ => V₀) (fun _ => hV₀)
    (fun _ => hB₀) c g hgBall hFinite
  exact ⟨B, hLarge⟩

#print Packet10AtomicAnnularOn
#print packet10AtomicAnnularOn_of_selectedLawFiniteCutoffNear

end TiltedIsing.Impl.RG.Weak51
