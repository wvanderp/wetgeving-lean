import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Vergadering2026

/-!
# Samenhang: de mededeling over schadeloosstelling bij omzetting (art. 2:71, 2:113, 2:181 en 2:223 BW)

De nv en de bv delen een aandeelhouder mee dat hij schadeloosstelling kan vragen "op de zelfde wijze als de oproeping tot een
algemene vergadering" (art. 2:71 lid 2 en 2:181 lid 2 en 3). Welke wijze dat is, staat voor de nv in art. 2:113 en voor de bv in
art. 2:223. De dag van de mededeling beslist of het recht van vóór of van na 1 januari 2027 geldt (`oproepingsversie`).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:71 lid 2, laatste zin: de dag waarop een nv meedeelde dat hij schadeloosstelling kan vragen, voor
`omzettingsverzoekOpTijd`. Een mededeling op een andere wijze dan de oproeping telt niet; dan loopt de maand nog niet. De vorm die
een rechter voor een vergadering vaststelde (art. 2:111), geldt hier niet. -/
@[artikel "2:71" 2]
def art2_71_lid2_meegedeeldOp (o : Opgeroepene) (middelen : List Oproepmiddel) (op : Dag) : Option Dag :=
  if ({ o with vormRechter := none } : Opgeroepene).goedOpgeroepenOp middelen op op false then some op else none

/-- Art. 2:181 lid 2 en 3: hetzelfde voor een bv, waar art. 2:223 de wijze van oproepen regelt. -/
@[artikel "2:181" 2, artikel "2:181" 3]
def art2_181_meegedeeldOp (notering : Notering) (statutenGeenEmail : Bool) (middelen : List Oproepmiddel) (op : Dag) : Option Dag :=
  if art2_223_goedOpgeroepenOp notering statutenGeenEmail middelen op op false then some op else none

/-- **Een brief laat de maand bij een nv alleen lopen als haar statuten brieven toelaten.** Staat dat er niet in, dan moest de nv in 2026 in
de krant adverteren, en kan de aandeelhouder die alleen een brief kreeg ook na twee maanden nog geld vragen. Een beursfonds moet
het ook op de website zetten. -/
theorem art2_71_lid2_verkeerdeBrief : let d := Datum.nr ⟨2026, 9, 1⟩
    let o : Opgeroepene := { opNaam := true }
    let b : Opgeroepene := { o with statutenBrief := true }
    let beurs : Opgeroepene := { b with notering := .gereglementeerdeMarkt }
    let vraagt := fun (o : Opgeroepene) (m : List Oproepmiddel) =>
      art2_71_schadeloosstelling .cooperatie false true d (art2_71_lid2_meegedeeldOp o m d) (some (d + 60))
    vraagt o [.brief] = true ∧ vraagt b [.brief] = false ∧ vraagt o [.landelijkDagblad] = false ∧ vraagt o [] = true ∧
    vraagt beurs [.brief] = true ∧ vraagt beurs [.brief, .website] = false ∧
    vraagt { o with vormRechter := some .brief } [.brief] = true ∧ art2_71_lid2_meegedeeldOp o [.website] d = none ∧
    art2_71_lid2_meegedeeldOp o [.website] (Datum.nr ⟨2027, 1, 1⟩) = some (Datum.nr ⟨2027, 1, 1⟩) := by decide +kernel

/-- **Bij een bv is de brief juist de gewone weg en telt de krant niet.** Een e-mail kan als de statuten dat niet uitsluiten, en in 2026
alleen als hij daarmee instemde. Zonder goede mededeling kan de houder van stemloze aandelen ook na twee maanden nog geld vragen. -/
theorem art2_181_krantTeltNiet : let d := Datum.nr ⟨2026, 9, 1⟩
    let mail := Oproepmiddel.email true true true
    let vraagt := fun (geenEmail : Bool) (m : List Oproepmiddel) =>
      ({ besluit := d, zonderStemOfWinst := true, gevraagd := some (d + 60),
         meegedeeld := art2_181_meegedeeldOp .geen geenEmail m d } : Omzettingshouder).schadeloosstelling
    vraagt false [.brief] .stichting = false ∧ vraagt false [.landelijkDagblad] .stichting = true ∧
    vraagt false [mail] .naamlozeVennootschap = false ∧ vraagt true [mail] .naamlozeVennootschap = true ∧
    vraagt false [.email false true true] .naamlozeVennootschap = true ∧
    art2_181_meegedeeldOp .geen false [.email false true false] (Datum.nr ⟨2027, 1, 1⟩) = some (Datum.nr ⟨2027, 1, 1⟩) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
