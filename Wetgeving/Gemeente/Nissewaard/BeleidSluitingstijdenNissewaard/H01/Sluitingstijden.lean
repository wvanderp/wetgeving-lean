import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Bijlage1.BebouwdeKommen

/-!
# Beleid sluitingstijden openbare inrichtingen Nissewaard (CVDR427013/1)

Beleidsregel van de burgemeester van 16 november 2016 (Gemeenteblad 2016, 168757), op grond van
art. 2:29 lid 4 APV Nissewaard 2016. Geldt op 9 februari 2024. Het beleid noemt zelf
sluitingstijden (art. 3 en 5) en zegt wanneer incidenteel ontheffing kan worden verleend
(art. 4 en 6). Alleen dat laatste volgt uit de bevoegdheid van APV 2:29 lid 3 en 4.

"Tussen X en Y uur" is het halfopen tijdvak `[X, Y)`, zoals in `Wetgeving/Gemeente/Nissewaard/APVNissewaard2020/Basis/Tijd.lean`.
-/

namespace Wetgeving.BeleidSluitingstijdenNissewaard

open Wetgeving.APVNissewaard2020.Bijlage1

/-- Art. 2: de horecacategorieën van de bestemmingsplannen in de dorpen. -/
@[artikel "2"]
inductive Categorie where
  /-- Snackbar, cafetaria, lunchroom, ijssalon, tearoom. -/
  | een
  /-- (Hotel-)restaurant, pannenkoekhuis, eetcafé, pizzeria. -/
  | twee
  /-- Café, bar, zalenverhuur voor bruiloften en partijen. -/
  | drie
  /-- Dancing, discotheek, casino, automatenhal. -/
  | vier
  /-- Bestemming Maatschappelijk, Sport of Recreatie – Dagrecreatie. -/
  | maatschappelijkSportRecreatie
  deriving DecidableEq, Repr

/-- De regimes van het beleid. -/
inductive Inrichting where
  /-- Een van de dorpen (art. 2–4). -/
  | dorp (kern : Kern) (categorie : Categorie)
  /-- Spijkenisse, binnen het horecaconcentratiegebied (tek. 01-60-1333; art. 5 lid 1). -/
  | horecaconcentratiegebied
  /-- Overige wijken van Spijkenisse, en Hekelingen (art. 5 lid 3). -/
  | overigSpijkenisseHekelingen
  /-- Spijkenisse of Hekelingen, met een paracommerciële vergunning (art. 5 lid 4). -/
  | paracommercieel
  deriving DecidableEq, Repr

/-- Art. 2 en 4: de zes dorpen van het beleid. -/
@[artikel "2"]
def art2_dorpen : List Kern :=
  [.abbenbroek, .geervliet, .heenvliet, .simonshaven, .oudenhoorn, .zuidland]

/-- Art. 3 lid 1 en 4: de dorpen die in het verbod zelf staan. -/
@[artikel "3"]
def art3_dorpen : List Kern := [.abbenbroek, .geervliet, .simonshaven, .oudenhoorn, .zuidland]

/-- Art. 3 lid 1 en 3: gesloten in de dorpen. Bij categorie 2 loopt de sluiting van maandag tot
en met donderdag vanaf 23.00 uur en op de andere dagen vanaf 24.00 uur, telkens tot 06.00 uur de
volgende dag. -/
@[artikel "3"]
def art3_gesloten (c : Categorie) (dag : Weekdag) (minuut : Nat) : Bool :=
  match c with
  | .een => inTijdvak (klok 22 0) (klok 24 0) minuut || inTijdvak 0 (klok 6 0) minuut
  | .twee =>
    inTijdvak 0 (klok 6 0) minuut ||
      ((dag == .maandag || dag == .dinsdag || dag == .woensdag || dag == .donderdag) &&
        inTijdvak (klok 23 0) (klok 24 0) minuut)
  | .drie | .vier =>
    if dag.isWeekend then inTijdvak (klok 3 0) (klok 6 0) minuut
    else inTijdvak (klok 1 0) (klok 6 0) minuut
  | .maatschappelijkSportRecreatie => inTijdvak (klok 1 0) (klok 7 0) minuut

/-- Art. 3 lid 4: wanneer het terras in de dorpen open mag zijn. -/
@[artikel "3" 4]
def art3_lid4_terrasOpen (dag : Weekdag) (minuut : Nat) : Bool :=
  match dag with
  | .maandag | .dinsdag | .woensdag | .donderdag => inTijdvak (klok 10 0) (klok 23 0) minuut
  | .vrijdag | .zaterdag => inTijdvak (klok 10 0) (klok 24 0) minuut
  | .zondag => inTijdvak (klok 12 0) (klok 23 0) minuut

/-- Art. 5: gesloten in Spijkenisse en Hekelingen. Lid 3 noemt maandag tot en met vrijdag en
zaterdag, maar niet zondag. -/
@[artikel "5"]
def art5_gesloten (i : Inrichting) (dag : Weekdag) (minuut : Nat) : Bool :=
  match i with
  | .dorp .. => false
  | .horecaconcentratiegebied =>
    if dag.isWeekend then inTijdvak (klok 5 30) (klok 7 0) minuut
    else inTijdvak (klok 1 0) (klok 7 0) minuut
  | .overigSpijkenisseHekelingen =>
    match dag with
    | .zaterdag => inTijdvak (klok 2 0) (klok 6 0) minuut
    | .zondag => false
    | _ => inTijdvak (klok 1 0) (klok 6 0) minuut
  | .paracommercieel => inTijdvak (klok 1 0) (klok 7 0) minuut

/-- De sluitingstijd volgens het beleid, letterlijk: art. 3 lid 1 bindt alleen de dorpen die het
noemt, art. 3 lid 3 noemt geen dorpen. -/
def gesloten (i : Inrichting) (dag : Weekdag) (minuut : Nat) : Bool :=
  match i with
  | .dorp k c =>
    (art3_dorpen.contains k || c == .maatschappelijkSportRecreatie) && art3_gesloten c dag minuut
  | _ => art5_gesloten i dag minuut

/-! ## Art. 4 en 6: incidentele ontheffing -/

/-- De grenzen voor een incidentele ontheffing. -/
structure Grens where
  aantalPerJaar : Nat
  /-- Hoogste duur in minuten na het sluitingsuur, als het beleid die noemt. -/
  maximumMinuten : Option Nat := none
  /-- Uiterste kloktijd, als het beleid die noemt. -/
  uiterlijk : Option Nat := none
  /-- Er moet een afkoelhalfuur volgen. -/
  afkoelhalfuur : Bool := false
  /-- Niet in de nacht van vrijdag op zaterdag en van zaterdag op zondag. -/
  nietWeekendnacht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4 lid 2–4 en art. 6: de grenzen per regime; `none` als er geen ontheffing komt. -/
@[artikel "4"]
def art4_art6_grens : Inrichting → Option Grens
  | .dorp _ .een => none
  | .dorp _ .twee => some { aantalPerJaar := 10, maximumMinuten := some 120 }
  | .dorp _ .maatschappelijkSportRecreatie => some { aantalPerJaar := 10, maximumMinuten := some 60 }
  | .dorp _ .drie | .dorp _ .vier =>
    some { aantalPerJaar := 5, maximumMinuten := some 60, afkoelhalfuur := true }
  | .horecaconcentratiegebied => some { aantalPerJaar := 5, nietWeekendnacht := true }
  | .overigSpijkenisseHekelingen => some { aantalPerJaar := 10, uiterlijk := some (klok 3 0) }
  | .paracommercieel => some { aantalPerJaar := 10, maximumMinuten := some 60 }

/-- De feiten bij een aanvraag om ontheffing. -/
structure Aanvraag where
  inrichting : Inrichting
  /-- Kalenderdag waarop de sluiting zonder ontheffing zou ingaan (zaterdag 05.30 uur ligt in de
  nacht van vrijdag op zaterdag). -/
  dag : Weekdag
  /-- Aantal ontheffingen dat de inrichting dit jaar al kreeg. -/
  eerderDitJaar : Nat
  /-- Gevraagde duur na het sluitingsuur, in minuten. -/
  minuten : Nat
  /-- Kloktijd waarop de inrichting met ontheffing sluit. -/
  eindtijd : Nat
  /-- Er volgt een afkoelhalfuur. -/
  afkoelhalfuurVolgt : Bool := false
  deriving DecidableEq, Repr

/-- Koppelpunt voor APV 2:29 lid 3 en 4: past de ontheffing binnen het beleid? -/
@[artikel "4"]
def art4_art6_binnenBeleid (a : Aanvraag) : Bool :=
  match art4_art6_grens a.inrichting with
  | none => false
  | some g =>
    decide (a.eerderDitJaar < g.aantalPerJaar) &&
      (match g.maximumMinuten with | none => true | some m => decide (a.minuten ≤ m)) &&
      (match g.uiterlijk with | none => true | some t => decide (a.eindtijd ≤ t)) &&
      (!g.afkoelhalfuur || a.afkoelhalfuurVolgt) && (!g.nietWeekendnacht || !a.dag.isWeekend)

/-! ## Art. 7 en 8 -/

/-- Gedragingen tijdens het afkoelhalfuur (art. 7 lid 3–6). -/
structure Afkoelhalfuur where
  muziek : Bool := false
  nieuweDrankenGeschonken : Bool := false
  etenswarenVerstrekt : Bool := false
  /-- Shoarma- of broodjeszaak (lid 5). -/
  shoarmaOfBroodjeszaak : Bool := false
  hoofdverlichtingAan : Bool := true
  sfeerverlichtingUit : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7 lid 1 en 2: voor wie het afkoelhalfuur geldt. -/
@[artikel "7" 2]
def art7_lid2_geldt (i : Inrichting) (drankEnHorecavergunning : Bool) : Bool :=
  drankEnHorecavergunning &&
    match i with
    | .dorp k _ => art2_dorpen.contains k
    | .horecaconcentratiegebied => true
    | _ => false

/-- Art. 7 lid 3–6: de regels tijdens het afkoelhalfuur. -/
@[artikel "7"]
def art7_nageleefd (a : Afkoelhalfuur) : Bool :=
  !a.muziek && !a.nieuweDrankenGeschonken && (!a.etenswarenVerstrekt || a.shoarmaOfBroodjeszaak) &&
    a.hoofdverlichtingAan && a.sfeerverlichtingUit

/-- Art. 8: de drive-through mag 24 uur per dag open zijn. "Bebouwde kom" lezen wij zoals in
APV 1:1; het beleid zelf geeft geen omschrijving. -/
@[artikel "8"]
def art8_driveThrough24uur (binnenBestemming overlast drankEnHorecavergunning : Bool)
    (l : Ligging) : Bool :=
  binnenBestemming && !overlast && !art1_1_binnenBebouwdeKom l && !drankEnHorecavergunning

/-- Art. 10: de dag na bekendmaking (2 december 2016), zonder einddatum. -/
@[artikel "10"]
def art10_looptijd : Looptijd := ⟨⟨2016, 12, 3⟩, none⟩

/-- Koppelpunt voor APV 2:29 lid 4: er zijn op de peildatum beleidsregels over ontheffing. -/
theorem art10_geldtOpPeildatum : art10_looptijd.geldtOp peildatum = true := by decide

/-! ## Stellingen -/

/-- Categorie 1 krijgt nooit ontheffing (art. 4 lid 4). -/
theorem art4_lid4_nooit (a : Aanvraag) (k : Kern) (h : a.inrichting = .dorp k .een) :
    art4_art6_binnenBeleid a = false := by
  simp [art4_art6_binnenBeleid, h, art4_art6_grens]

/-- **Bevinding.** Heenvliet staat in art. 2 en 4, maar niet in het verbod van art. 3 lid 1. Een
Heenvliets café van categorie 3 heeft letterlijk geen sluitingstijd in dit beleid; een café in
Zuidland wel. -/
theorem art3_heenvlietOntbreekt :
    (∀ dag minuut, gesloten (.dorp .heenvliet .drie) dag minuut = false) ∧
    gesloten (.dorp .zuidland .drie) .maandag (klok 2 0) = true := by
  refine ⟨fun dag minuut => ?_, by decide⟩
  have h : (art3_dorpen.contains Kern.heenvliet ||
      Categorie.drie == .maatschappelijkSportRecreatie) = false := by decide
  simp only [gesloten, h, Bool.false_and]

/-- **Bevinding.** Art. 5 lid 3 noemt de zondag niet: in de overige wijken van Spijkenisse en in
Hekelingen geldt op zondag volgens het beleid geen sluitingstijd. -/
theorem art5_lid3_zondagOntbreekt (minuut : Nat) :
    gesloten .overigSpijkenisseHekelingen .zondag minuut = false := rfl

/-- **Bevinding.** Het afkoelhalfuur sluit volgens art. 1 aan ná het sluitingsuur. In de dorpen
valt het (03.00–03.30 uur, art. 3 lid 2) dus in de sluitingstijd van art. 3 lid 1; in het
horecaconcentratiegebied (05.00–05.30 uur, art. 5 lid 2) juist ervoor. -/
theorem art7_afkoelhalfuurVerschil :
    gesloten (.dorp .zuidland .drie) .zaterdag (klok 3 15) = true ∧
    gesloten .horecaconcentratiegebied .zaterdag (klok 5 15) = false := by decide

/-- De vijfde ontheffing voor een café in Zuidland kan, de zesde niet. -/
example : let a : Aanvraag := ⟨.dorp .zuidland .drie, .zaterdag, 4, 60, klok 4 0, true⟩
    art4_art6_binnenBeleid a = true ∧ art4_art6_binnenBeleid { a with eerderDitJaar := 5 } = false := by
  decide

end Wetgeving.BeleidSluitingstijdenNissewaard
