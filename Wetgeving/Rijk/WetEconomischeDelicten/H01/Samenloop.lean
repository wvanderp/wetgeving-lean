import Wetgeving.Rijk.WetEconomischeDelicten.H01.Delicten

/-!
# Wet op de economische delicten: bepalingen in twee categorieën

De categorie bepaalt of een delict een misdrijf kan zijn en hoe zwaar de straf is. Staat een bepaling in twee
categorieën, dan moet de wet dus zeggen wanneer welke geldt. Hier staat het bewijs dat zij dat bij elk
genoemd artikel doet: steeds is ten minste één van de twee vermeldingen beperkt.
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Noemen twee bepalingen (deels) hetzelfde artikel, lid en onderdeel? Vermeldingen zonder artikelnummer
blijven buiten beschouwing. -/
def Bepaling.raakt (a b : Bepaling) : Bool :=
  (match a.van, b.van with
    | some x, some y => x.le (b.tot.getD y) && y.le (a.tot.getD x)
    | _, _ => false) &&
  (a.leden.isEmpty || b.leden.isEmpty || a.leden.any b.leden.contains) &&
  (a.onder.isEmpty || b.onder.isEmpty || a.onder.any b.onder.contains)

/-- De bepalingen die twee vermeldingen allebei zonder enige voorwaarde noemen. -/
def onbeperktDubbel (m n : Vermelding) : List (Wet × Bepaling) :=
  if m.wet = n.wet ∧ m.mits = none ∧ n.mits = none then
    (m.bepalingen.filter fun a => a.voorwaarde.isNone &&
      n.bepalingen.any fun b => b.voorwaarde.isNone && a.raakt b).map (m.wet, ·)
  else []

/-- Alle paren van verschillende categorieën, elk paar één keer. -/
def categorieparen : List (Categorie × Categorie) :=
  lijstcategorieen.zipIdx.flatMap fun (c, i) => (lijstcategorieen.drop (i + 1)).map (c, ·)

/-- **Geen onbeperkte overlap.** Geen enkele bepaling staat zonder voorwaarde in twee categorieën. -/
theorem geenOnbeperkteOverlap :
    (categorieparen.flatMap fun (c, d) => c.lijst.flatMap fun m => d.lijst.flatMap (onbeperktDubbel m)) =
      [] := by decide +kernel

/-- Eén vermelding is in de ene categorie beperkt en in de andere niet: art. 5.10 lid 1 Wet dieren valt onder
1° in de uitoefening van een bedrijf, en altijd onder 4°. In een bedrijf telt hier de zwaarste. -/
example :
    let v (s : List String) : Voorschrift :=
      { wet := .wetDieren, artikel := nr!"5.10", lid := some 1, vervuld := s }
    (v []).feitsoort true = some .overtreding ∧
    (v ["in de uitoefening van een bedrijf"]).feitsoort true = some .misdrijf := by decide +kernel

/-- **Dezelfde vergunningvoorschriften in twee categorieën.** Art. 1a noemt overtreding van voorschriften bij
een toestemming op grond van art. 7 of 21 Visserijwet 1963 onder 1° én onder 3°, in dezelfde woorden. -/
theorem visserijwet_dubbel :
    let s := "voorschriften verbonden aan een toestemming of huurovereenkomst op grond van 7 lid 2 en 21 lid 2"
    ({ wet := .visserijwet1963, artikel := nr!"7", vervuld := [s] } : Voorschrift).categorieen =
      [.art1a .onder1, .art1a .onder3] := by decide +kernel

end Wetgeving.WetEconomischeDelicten
