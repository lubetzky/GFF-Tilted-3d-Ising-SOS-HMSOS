-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDF
public import TiltedIsing.Impl.RG.AtomicAnnularSelectedLawNear
public import TiltedIsing.Impl.RG.AtomicNativeBulkResponseOn
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
public import TiltedIsing.Impl.RG.ChiralityDictionary
public import TiltedIsing.Impl.Reference.C3NativeRun
import Mathlib.Tactic

/-! # Selected-law assembly for the derivative-first reference core -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The selected stopped run supplies the matched native coupling, transported density
coefficients, lattice telescope, derivative-first reference core, and tested majorant. -/
def Packet9AtomicNativeCancellationCoreDFOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    let D := A.trajectory.native
    let R := packet7C3ReferenceDensityHistory D J.inverse _
      (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
    let u := R.coupling A.trajectory.quarticLimit
    let G := R.wardParameters A.trajectory.quarticLimit
    let χ := D.shell.referenceLatticeProfile
    ∃ densityAt : Packet8NativeSelectedDensityAt A.matched R C,
      let c := packet9ChiralityTransport D densityAt.c
      ∃ (B₀ : HmsosCanonicalAnalyticBulkResponse)
        (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
        (hShell : ∀ E j,
          (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
        let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
        ∃ (w δ : ℝ) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
          (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (V₀ : ℝ)
          (hG : ReferenceLatticeWardHasGaussianWidth G w) (hδ : 0 < δ) (hw : δ ≤ w)
          (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
          (hS₀ : S₀ ∈ K) (hV₀ : 1 ≤ V₀) (hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0),
          Packet9LatticeTestedTelescope B ∧
            Packet9ReferenceNativeCancellationCoreDF D u c ∧
            Packet9TestedMajorant B D u c

/-- Convert the derivative-first core on a selected run into the eventual component bundle
consumed. The selected density record fixes `u` and `c` throughout the conversion. -/
theorem packet9AtomicSelectedNearComponentsOn_of_nativeCancellationCoreDF
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ)
    (hComponents : Packet9AtomicNativeCancellationCoreDFOn P C) :
    Packet8AtomicEventuallyOn P (fun A _ =>
      let ν := ((P.pressureChart _ A.stopped _ _ _ _).data.law
        A.point.val A.point.property)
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
            ∃ (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ),
              ∀ᶠ g : ℂ in 𝓝 (0 : ℂ),
                let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
                Packet9LatticeTestedTelescope B ∧
                  Packet9ReferenceTestedTelescope D u G χ
                    (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g ∧
                  Packet9TestedMajorant B D u c) := by
  unfold Packet9AtomicNativeCancellationCoreDFOn at hComponents
  unfold Packet8AtomicEventuallyOn at hComponents ⊢
  filter_upwards [hComponents] with β₀ hAt
  intro hbase β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  obtain ⟨densityAt, B₀, hUV, hShell, w, δ, K, S₀, V₀, hG, hδ, hw, hK, hvol,
    hS₀, hV₀, hB₀, hLattice, hCore, hMajorant⟩ := hAt hbase β hβ hb x y hx
  let D := A.trajectory.native
  let R := packet7C3ReferenceDensityHistory D J.inverse _
    (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
  let u := R.coupling A.trajectory.quarticLimit
  let G := R.wardParameters A.trajectory.quarticLimit
  let χ := D.shell.referenceLatticeProfile
  let c := packet9ChiralityTransport D densityAt.c
  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
  let T₀ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => Real.sqrt V₀ • S₀
  have hT₀ : ∀ i, (T₀ i).det ≠ 0 := fun _ => hB₀
  have hshape : ∀ i, ∃ q : Matrix (Fin 2) (Fin 2) ℝ × ℝ,
      q.1 ∈ K ∧ 1 ≤ q.2 ∧ T₀ i = Real.sqrt q.2 • q.1 := by
    intro i
    exact ⟨(S₀, V₀), hS₀, hV₀, rfl⟩
  have hReference := packet9ReferenceTestedTelescope_of_nativeCancellationCoreDF
    G hG hδ hw χ K hK hvol T₀ hT₀ hshape D u c hCore
  refine ⟨B₀, hUV, hShell, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK,
    hvol, hS₀, hV₀, hB₀, D, u, c, ?_⟩
  filter_upwards [hReference] with g hReference
  simpa only [A, B] using And.intro hLattice (And.intro hReference hMajorant)

/-- Apply the selected-law assembler after deriving its eventual components from the
matched native cancellation core. -/
theorem packet10AtomicAnnularOn_of_selectedLawNativeCancellationCoreDF
    (I : ∀ F : Family, ∀ hF : Admissible F,
      Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {C : ∀ F : Family, ∀ hF : Admissible F, ℝ}
    (hComponents : ∀ F hF,
      Packet9AtomicNativeCancellationCoreDFOn (I F hF) (C F hF)) :
    Packet10AtomicAnnularOn I := by
  apply packet10AtomicAnnularOn_of_selectedLawFiniteCutoffNear I
  intro F hF
  exact packet9AtomicSelectedNearComponentsOn_of_nativeCancellationCoreDF
    (I F hF) (C F hF) (hComponents F hF)

#print Packet9AtomicNativeCancellationCoreDFOn
#print packet9AtomicSelectedNearComponentsOn_of_nativeCancellationCoreDF
#print packet10AtomicAnnularOn_of_selectedLawNativeCancellationCoreDF

end TiltedIsing.Impl.RG.Weak51
