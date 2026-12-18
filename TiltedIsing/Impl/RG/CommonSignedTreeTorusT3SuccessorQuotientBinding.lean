-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientUVSeed

/-! # Evaluating the physical cutoff at a native upper child -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The upper covariance is read from the exact primitive child slots.
Both the selected lines and the grouped residual matrix use this same
covariance and the same native occurrence owners. -/
theorem QuotientProductionCutoff.covariance_eq_ownerSlots {T : RGTorusShape}
    (F : QuotientProductionCutoff T) (w : SourceWord) (u : Fin F.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex F.family w (physicalT3QuotientWindow Γ[T] F.internal))
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ) :
    let p' := physicalT3QuotientProductionEquiv Γ[T] F.family w F.internal p
    let l (t : Fin (F.pairs + F.pairs + F.degree)) :=
      (F.childWord w u p (F.family.owner t)).2 (F.family.wordSlot t)
    jetKernelOneStepCovariance g p'.2.2.1.val =
      Matrix.of fun i j =>
        g (l (Fin.castAdd F.degree (Fin.castAdd F.pairs i)))
          (l (Fin.castAdd F.degree (Fin.natAdd F.pairs j))) := by
  intro p' l
  have hl (s : Fin (F.pairs + F.pairs)) : l (Fin.castAdd F.degree s) = p'.2.2.1.val s := by
    have hs := F.childWord_ownerSlot w u p (Fin.castAdd F.degree s)
    change l (Fin.castAdd F.degree s) =
      Fin.append p'.2.2.1.val (fun j : Fin F.degree => u (p'.2.1 j)) (Fin.castAdd F.degree s) at hs
    exact hs.trans (Fin.append_left p'.2.2.1.val (fun j : Fin F.degree => u (p'.2.1 j)) s)
  ext i j
  change g (p'.2.2.1.val (Fin.castAdd F.pairs i)) (p'.2.2.1.val (Fin.natAdd F.pairs j)) =
    g (l (Fin.castAdd F.degree (Fin.castAdd F.pairs i)))
      (l (Fin.castAdd F.degree (Fin.natAdd F.pairs j)))
  exact (congrArg₂ g (hl (Fin.castAdd F.pairs i)) (hl (Fin.natAdd F.pairs j))).symm

/-- At a native upper address the child consumes precisely the ordered
subword of its source allocation and the absolute site word of that
child. The amplitude on the right is still in raw kernel units. -/
theorem physicalPreparedUpperChild_eq_atomSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (B : QuotientProductionCutoff T)
    (u : Fin B.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex B.family w (physicalT3QuotientWindow Γ[T] B.internal))
    (i : Fin (B.order + 1)) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let wi := subword w p.1 i
    let v := B.childWord w u p i
    physicalPreparedQuotientCoefficient D β ξ hT G S O cut r out F V R k wi v =
      ∑ a : PreparedQuotientAtom G R (F.Atom G) k wi v,
        preparedQuotientAtomWeight G (movingNativeChart O) V R
          (F.atomWeight D β ξ hT cut G.twist G C L (preparedUVResidualDiagonal G S O 0)) k wi v a :=
  physicalPreparedQuotientCoefficient_eq_atomSum D β ξ hT G S O cut r out F V R
    k (subword w p.1 i) (B.childWord w u p i)

/-- Distribute the physical prepared input at a native upper vertex
before collecting the result in the exterior algebra. Every child atom
keeps its own ordered source and absolute site word. -/
theorem physicalPreparedUpperContraction_eq_atomSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (B : QuotientProductionCutoff T)
    (u : Fin B.degree → JetLeg × Q[T]) :
    let A := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let g := quotientShellPairing G A V k
    let amp := preparedQuotientAtomWeight G A V R
      (F.atomWeight D β ξ hT cut G.twist G C L (preparedUVResidualDiagonal G S O 0)) k
    B.coefficient g (physicalPreparedQuotientCoefficient D β ξ hT G S O cut r out F V R k) w u =
      ∑ p : PhysicalT3ProductionVertex B.family w (physicalT3QuotientWindow Γ[T] B.internal),
        ∑ h : (i : Fin (B.order + 1)) → B.ChildFibre w u p i (PreparedQuotientAtom G R (F.Atom G) k),
          B.vertexWeight g w p *
            ∏ i, amp (subword w p.1 i) (B.childWord w u p i) (h i).val := by
  intro A C L g amp
  exact B.coefficient_eq_occurrenceSum_of_childSum g
    (physicalPreparedQuotientCoefficient D β ξ hT G S O cut r out F V R k)
    (PreparedQuotientAtom G R (F.Atom G) k) amp
    (physicalPreparedQuotientCoefficient_eq_atomSum D β ξ hT G S O cut r out F V R k) w u

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

