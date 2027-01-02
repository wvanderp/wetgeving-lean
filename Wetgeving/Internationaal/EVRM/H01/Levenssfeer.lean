import Basis.Verwijzing

/-!
# EVRM, art. 8 en 10: privéleven en vrijheid van meningsuiting

Bron: BWBV0001000, toestand 1 augustus 2021, Engelse tekst (authentiek). <https://wetten.overheid.nl/BWBV0001000/2021-08-01>
-/

namespace Wetgeving.EVRM

/-- Het recht waarin wordt ingegrepen. -/
@[artikel "8" 1, artikel "10" 1]
inductive Vrijheid where
  /-- Art. 8: "private and family life, his home and his correspondence". -/
  | priveleven
  /-- Art. 10: meningen hebben, en informatie ontvangen en verspreiden. -/
  | meningsuiting
  deriving DecidableEq, Repr

/-- De doelen waarvoor een inbreuk mag (art. 8 lid 2 en 10 lid 2). -/
@[artikel "8" 2, artikel "10" 2]
inductive Inbreukdoel where
  | nationaleVeiligheid | openbareVeiligheid | ordeOfMisdaad | gezondheidOfZeden | rechtenVanAnderen
  /-- Alleen art. 8. -/
  | economischWelzijn
  /-- Alleen art. 10. -/
  | territorialeIntegriteit | vertrouwelijkeInformatie | gezagRechter
  deriving DecidableEq, Repr

@[artikel "8" 2, artikel "10" 2]
def Inbreukdoel.past : Inbreukdoel → Vrijheid → Bool
  | .economischWelzijn, v => v == .priveleven
  | .territorialeIntegriteit, v | .vertrouwelijkeInformatie, v | .gezagRechter, v => v == .meningsuiting
  | _, _ => true

/-- Art. 8 lid 2 en 10 lid 2: mag een openbaar gezag in de vrijheid ingrijpen? Alleen bij wet, voor een van de doelen, en als dat "necessary in a
democratic society" is (oordeel). -/
@[artikel "8" 2, artikel "10" 2]
def inbreukToegestaan (v : Vrijheid) (bijWet noodzakelijk : Bool) (doel : Inbreukdoel) : Bool := bijWet && noodzakelijk && doel.past v

/-- **Zonder wet mag de overheid niemand heimelijk filmen, hoe nodig het ook is**, en het economisch welzijn van het land is wel een reden om in
iemands privéleven te kijken, maar niet om hem het zwijgen op te leggen. -/
theorem art8_wetNodig (v : Vrijheid) (n : Bool) (d : Inbreukdoel) : inbreukToegestaan v false n d = false ∧
    inbreukToegestaan .priveleven true true .economischWelzijn = true ∧ inbreukToegestaan .meningsuiting true true .economischWelzijn = false := by
  refine ⟨by simp [inbreukToegestaan], by decide, by decide⟩

/-- **Privacy en persvrijheid kunnen elkaar allebei beperken**: bij beide zijn de rechten van anderen een geldig doel. Het verdrag kiest niet. -/
theorem art8_en_10_botsen (v : Vrijheid) : inbreukToegestaan v true true .rechtenVanAnderen = true := by cases v <;> decide

/-- **Een geheim bewaren is een reden om iemand te laten zwijgen, niet om hem te bespioneren.** Die drie doelen staan alleen in art. 10. -/
theorem art10_eigenDoelen : [Inbreukdoel.territorialeIntegriteit, .vertrouwelijkeInformatie, .gezagRechter].all (fun d => d.past .meningsuiting && !d.past .priveleven) = true := by decide

end Wetgeving.EVRM
