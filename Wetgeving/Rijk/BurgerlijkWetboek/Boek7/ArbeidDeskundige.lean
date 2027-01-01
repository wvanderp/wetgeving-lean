import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAfwijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.BehandelingDossier

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: de verklaring van een deskundige bij loon tijdens ziekte en re-integratie (art. 7:629a en 7:658b)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Art. 7:658b lid 3, 4, 5 en 7 heeft voor de re-integratie dezelfde tekst als art. 7:629a; die regels staan daarom hier, met beide artikelen erbij. `Werknemerseis.afwijzen` krijgt de punten mee waarover een verklaring nodig is. De vordering van art. 7:658b zelf staat in `ArbeidReintegratie.lean`.

**Lezingen.**
1. *De verklaring (lid 1).* Zij moet gaan over wat wordt betwist: de verhindering, de nakoming van 7:660a, of allebei. Andere lezing: zij gaat altijd over allebei.
2. *Een andere aanwijzer (lid 7).* De cao of regeling zet hem in de plaats van het UWV: de deskundige "wordt" dan door die ander aangewezen. Andere lezing: hij komt ernaast, en een verklaring via het UWV blijft ook goed.

**Invoer.** Of iets wordt betwist, wat in redelijkheid van de werknemer kan worden gevergd, en wat de persoonlijke levenssfeer onevenredig schaadt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De verklaring van een deskundige (art. 7:629a; ook bruikbaar voor 7:658b) -/

/-- Waarover de verklaring gaat. -/
@[artikel "7:629a" 1, artikel "7:658b" 1]
inductive Verklaringspunt where
  /-- "de verhindering van de werknemer om de bedongen of andere passende arbeid te verrichten" -/
  | verhindering
  /-- "diens nakoming van de verplichtingen, bedoeld in artikel 660a" -/
  | nakomingWerknemer
  /-- Art. 7:658b: de nakoming van art. 7:658a lid 2 door de werkgever. -/
  | nakomingWerkgever
  deriving DecidableEq, Repr

/-- Art. 7:629a lid 1: de punten bij een vordering tot betaling van loon bij ziekte. Voor art. 7:658b is het `[.nakomingWerkgever]`. -/
@[artikel "7:629a" 1]
def art7_629a_punten : List Verklaringspunt := [.verhindering, .nakomingWerknemer]

/-- Wie de deskundige heeft aangewezen. -/
@[artikel "7:629a" 1, artikel "7:629a" 7, artikel "7:658b" 7]
inductive Deskundigenbenoeming where
  | uwv
  /-- De ander die in een cao of regeling is genoemd. -/
  | genoemdeAnder
  /-- Iemand anders, zoals de werknemer zelf. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 7:629a en 7:658b, lid 1 en 7: is de deskundige door de goede instantie aangewezen? `anderIn`: waarin is bepaald dat een ander dan het UWV hem aanwijst; `none`: nergens. Alleen in een cao of regeling kan dat, en dan komt die ander in de plaats van het UWV (lezing 2). -/
@[artikel "7:629a" 1, artikel "7:629a" 7, artikel "7:658b" 1, artikel "7:658b" 7]
def Deskundigenbenoeming.goed (d : Deskundigenbenoeming) (anderIn : Option Afspraakbron) : Bool := d == if anderIn.any collectieveBronnen.contains then .genoemdeAnder else .uwv

vereist WetStructuurUitvoeringsorganisatieWerkEnInkomen art "2" lid 1 voor Deskundigenbenoeming.goed omdat "art. 7:629a lid 1: het UWV, met de taken van hoofdstuk 5"

/-- Een eis van een werknemer waarbij een verklaring kan horen. -/
@[artikel "7:629a" 1, artikel "7:629a" 2]
structure Werknemerseis where
  /-- De verklaring bij de eis: wie de deskundige aanwees, en de punten waarover zij gaat. -/
  verklaring : Option (Deskundigenbenoeming × List Verklaringspunt) := none
  /-- De punten die de werkgever betwist. -/
  betwist : List Verklaringspunt
  /-- Lid 7: waarin is bepaald dat een ander dan het UWV de deskundige aanwijst. -/
  anderIn : Option Afspraakbron := none
  /-- Lid 2: overleggen kan "in redelijkheid niet van de werknemer … worden gevergd" (open norm). -/
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:629a lid 1 en 2: moet de rechter de vordering afwijzen omdat de verklaring ontbreekt? `punten`: waarover bij deze vordering een verklaring nodig is. De rechter heeft geen keus: hij "wijst … af". -/
@[artikel "7:629a" 1, artikel "7:629a" 2, artikel "7:629a" 7]
def Werknemerseis.afwijzen (e : Werknemerseis) (punten : List Verklaringspunt) : Bool :=
  !e.nietTeVergen && (punten.filter e.betwist.contains).any fun p => !e.verklaring.any fun (door, over) => door.goed e.anderIn && over.contains p

/-- **Zonder verklaring van het UWV verliest de werknemer, hoe ziek hij ook was**, tenzij de werkgever de ziekte niet betwist of de verklaring niet van hem is te vergen. De verklaring moet gaan over wat wordt betwist. Een eigen arts is niet genoeg. Wijst de cao een ander aan, dan moet de verklaring van diens deskundige komen; in een gewone overeenkomst kan dat niet worden geregeld. -/
theorem art7_629a_lid1_lid2 : let a (e : Werknemerseis) := e.afwijzen art7_629a_punten
    a { betwist := [.verhindering] } = true ∧ a { betwist := [.nakomingWerknemer] } = true ∧ a { betwist := [] } = false ∧ a { betwist := [.verhindering], nietTeVergen := true } = false ∧ a { betwist := [.verhindering], verklaring := some (.uwv, [.verhindering]) } = false ∧
    a { betwist := [.verhindering, .nakomingWerknemer], verklaring := some (.uwv, [.verhindering]) } = true ∧ a { betwist := [.verhindering], verklaring := some (.overig, [.verhindering]) } = true ∧
    (let c (door : Deskundigenbenoeming) (bron : Afspraakbron) := a { betwist := [.verhindering], verklaring := some (door, [.verhindering]), anderIn := some bron };
      c .genoemdeAnder .cao = false ∧ c .genoemdeAnder .bestuursorgaan = false ∧ c .genoemdeAnder .schriftelijk = true ∧ c .uwv .cao = true ∧ c .uwv .schriftelijk = false) ∧ a { betwist := [.nakomingWerkgever] } = false ∧ ({ betwist := [.nakomingWerkgever] } : Werknemerseis).afwijzen [.nakomingWerkgever] = true := by decide

/-- Art. 7:629a lid 3 en 7:658b lid 3: voldoet de deskundige aan zijn plicht? Die bestaat zodra hij "zijn benoeming heeft aanvaard". -/
@[artikel "7:629a" 3, artikel "7:658b" 3]
def art7_629a_lid3_voldaan (aanvaard onpartijdig naarBesteWeten : Bool) : Bool := !aanvaard || (onpartijdig && naarBesteWeten)

/-- Art. 7:629a lid 4 en 7:658b lid 4, eerste zin: mag de deskundige deze inlichtingen bij de behandelend arts inwinnen? Alleen als hij zelf arts is en zij voor zijn onderzoek van belang zijn. -/
@[artikel "7:629a" 4, artikel "7:658b" 4]
def art7_629a_lid4_inwinnen (deskundigeIsArts vanBelang : Bool) : Bool := deskundigeIsArts && vanBelang

/-- Art. 7:629a lid 4 en 7:658b lid 4, tweede zin: moet de behandelend arts ze geven? Alleen "de gevraagde inlichtingen", en "voor zover daardoor de persoonlijke levenssfeer van de werknemer niet onevenredig wordt geschaad". -/
@[artikel "7:629a" 4, artikel "7:658b" 4]
def art7_629a_lid4_verstrekken (deskundigeIsArts vanBelang gevraagd onevenredigGeschaad : Bool) : Bool := art7_629a_lid4_inwinnen deskundigeIsArts vanBelang && gevraagd && !onevenredigGeschaad

/-- **De behandelend arts mag de deskundige inlichten zonder toestemming van de patiënt** (art. 7:457 lid 1, laatste zin), want de wet verplicht hem ertoe, maar alleen over wat de deskundige vroeg. Is de deskundige geen arts, of schaadt het de werknemer onevenredig, dan geldt het medisch geheim gewoon. -/
theorem art7_629a_lid4_geheim (p : Patient) (op : Datum) (arts belang gevraagd schaadt : Bool) :
    Inlichtingenvrager.ander.magInlichtingen p op { wettelijkVerplicht := art7_629a_lid4_verstrekken arts belang gevraagd schaadt } = (arts && belang && gevraagd && !schaadt) := by
  cases arts <;> cases belang <;> cases gevraagd <;> cases schaadt <;> rfl

/-- **Onpartijdig en naar beste weten, allebei**, maar pas na het aanvaarden van de benoeming. -/
theorem art7_629a_lid3_beide (o b : Bool) : art7_629a_lid3_voldaan true o b = (o && b) ∧ art7_629a_lid3_voldaan false o b = true := by cases o <;> cases b <;> decide

/-- Wie om een nadere toelichting vraagt. -/
@[artikel "7:629a" 5, artikel "7:658b" 5]
inductive Toelichtingsinitiatief where
  | werkgever | werknemer
  /-- "ambtshalve" -/
  | rechter
  /-- Een buitenstaander, zoals de deskundige zelf. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:629a lid 5 en 7:658b lid 5: kan de rechter op dit initiatief bevelen dat de deskundige zijn verklaring, schriftelijk of mondeling, toelicht of aanvult? Het hoeft niet. -/
@[artikel "7:629a" 5, artikel "7:658b" 5]
def Toelichtingsinitiatief.kanBevelen (i : Toelichtingsinitiatief) : Bool := i != .ander

/-- **Beide partijen kunnen het vragen, en de rechter kan het uit zichzelf.** -/
theorem art7_629a_lid5_wie (i : Toelichtingsinitiatief) : i.kanBevelen = true ↔ i = .werkgever ∨ i = .werknemer ∨ i = .rechter := by cases i <;> decide

/-- Art. 7:629a lid 6: welke kosten van de werkgever de werknemer moet betalen: alleen "in geval van kennelijk onredelijk gebruik van procesrecht". `volgens237`: wat art. 237 Rv anders zou geven. -/
@[artikel "7:629a" 6]
def art7_629a_lid6_kosten (kennelijkOnredelijk : Bool) (volgens237 : Nat) : Nat := if kennelijkOnredelijk then volgens237 else 0

vereist WetboekVanBurgerlijkeRechtsvordering art "237" voor art7_629a_lid6_kosten omdat "de veroordeling in de kosten van de wederpartij"

/-- **Een zieke werknemer die zijn zaak verliest, betaalt de advocaat van de werkgever niet**, tenzij hij kennelijk onredelijk procedeerde. -/
theorem art7_629a_lid6_verlies (k : Nat) : art7_629a_lid6_kosten false k = 0 ∧ art7_629a_lid6_kosten true k = k := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
