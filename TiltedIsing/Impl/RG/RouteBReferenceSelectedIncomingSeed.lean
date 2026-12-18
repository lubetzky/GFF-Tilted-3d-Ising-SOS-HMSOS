-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
import TiltedIsing.Impl.RG.RouteBReferenceIncomingClause
import TiltedIsing.Impl.RG.RouteBReferenceSeed

/-! # The shell-zero case of the selected incoming Fourier identity -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- At the selected derivative seed, the prepared lattice prefix and the
alternated plane seed have the same summed Fourier read, including the
zero on nonzero reciprocal transfer. The disc is common to all source
truncations and to every allowed band. -/
theorem packet9RouteB_selectedIncomingSeed
    (support ρ : ℝ) (hsupport : 0 < support) (hρ : 0 < ρ) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2*band < Real.pi →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        ∀ M : ℕ,
          let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin)
          let U : SelectedPlaneWords := fun f n β col =>
            ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
              (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
                (fun x => x ∘ Sum.map π.symm id)
          Packet9RouteBPreparedIncomingOnBand D 0 band M (Q.sourcePrepared 0) U := by
  obtain ⟨S, hS, H⟩ := packet9RouteBReferenceSeed_hasSum_on_selected support ρ hsupport hρ
  refine ⟨S, hS, ?_⟩
  intro W b s P hs band hband hπ
  obtain ⟨δ, hδ, hSeed⟩ := H P hs
  refine ⟨δ, hδ, ?_⟩
  intro i g hg A D F hfin c hPin Z Q M B U
  apply packet9RouteB_preparedIncomingOnBand_of_labelReadout
  intro n _ col f hf he χ τ α hCharge p η hp hη z hRec
  exact hSeed i g hg.le band hband hπ c F hfin hPin n col f hf he χ τ p η
    hCharge hp hη hRec

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
