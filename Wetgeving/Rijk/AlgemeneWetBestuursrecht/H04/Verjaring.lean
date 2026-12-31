import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Geldschulden

/-!
# Awb, afdeling 4.4.3 (art. 4:104–4:111): verjaring van geldschulden

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

`Verjaringsfeiten.laatsteDag` rekent met stuiting en verlenging samen uit tot en met welke dag de vordering nog bestaat.
-/

namespace Wetgeving.Awb

open BurgerlijkWetboek (termijnEinde)

/-- Manieren om de verjaring te stuiten (art. 4:105–4:107). -/
@[artikel "4:105", artikel "4:106", artikel "4:107"]
inductive Stuitingswijze where
  /-- Art. 4:105 lid 1: daad van rechtsvervolging, volgens art. 3:316 BW. -/
  | rechtsvervolging
  /-- Art. 4:105 lid 2: de schuldenaar erkent het recht op betaling. -/
  | erkenning
  /-- Art. 4:106: aanmaning (art. 4:112), beschikking tot verrekening, dwangbevel of tenuitvoerlegging daarvan. -/
  | aanmaningOfDwangbevel
  /-- Art. 4:107: schriftelijke aanmaning, of schriftelijke mededeling met ondubbelzinnig voorbehoud. -/
  | schriftelijkVoorbehoud
  deriving DecidableEq, Repr

/-- Art. 4:105 lid 1: een daad van rechtsvervolging stuit "overeenkomstig artikel 316, eerste lid, van Boek 3 van het Burgerlijk Wetboek". Van dat artikel telt hier de handeling zelf: een eis of een andere daad in de vereiste vorm. De tweede zin (art. 3:316 lid 2 BW, de eis die mislukt) zit in `Vervolgingsdaad.gevolg`. -/
@[artikel "4:105" 1]
def art4_105_lid1_stuit (h : BurgerlijkWetboek.Stuitingshandeling) (op : Dag) : Bool := match h with
  | .eis _ | .rechtsvervolging .. => h.gevolg true op != .geen
  | _ => false

/-- **Een brief is geen daad van rechtsvervolging.** Een burger stuit met een brief via art. 4:107, een bestuursorgaan alleen met een aanmaning van art. 4:112. -/
theorem art4_105_brief (s : Bool) (d : Option (Dag × BurgerlijkWetboek.Vervolgingsdaad)) (op : Dag) : art4_105_lid1_stuit (.aanmaning s d) op = false := rfl

/-- Wie de schuldeiser is. -/
inductive Schuldeiser where
  /-- Een bestuursorgaan dat van een burger geld krijgt. -/
  | bestuursorgaan
  /-- Een burger of bedrijf dat van een bestuursorgaan geld krijgt. -/
  | wederpartij
  /-- Een bestuursorgaan dat van een ander bestuursorgaan geld krijgt (art. 4:109). -/
  | bestuursorgaanTegenBestuursorgaan
  deriving DecidableEq, Repr

/-- Art. 4:105–4:107 en 4:109: deze schuldeiser kan zo stuiten. Een bestuursorgaan dat een ander bestuursorgaan
aanspreekt, kan art. 4:107 niet gebruiken; art. 4:106 geldt voor elk bestuursorgaan. -/
@[artikel "4:105" 1, artikel "4:105" 2, artikel "4:106", artikel "4:107", artikel "4:109"]
def Stuitingswijze.beschikbaar (s : Schuldeiser) : Stuitingswijze → Bool
  | .rechtsvervolging | .erkenning => true
  | .aanmaningOfDwangbevel => s != .wederpartij
  | .schriftelijkVoorbehoud => s == .wederpartij

/-- Oorzaken van verlenging (art. 4:111). -/
@[artikel "4:111"]
inductive Art4_111_Oorzaak where
  /-- Lid 1. -/
  | uitstel
  /-- Lid 2 onder a. -/
  | surseance
  /-- Lid 2 onder b. -/
  | faillissement
  /-- Lid 2 onder c. -/
  | schuldsanering
  /-- Lid 2 onder d: de tenuitvoerlegging van een dwangbevel is geschorst door een rechtsgeding. `van` is dan de dag
  waarop het geding bij de burgerlijke rechter aanhangig is gemaakt. -/
  | geschorstDwangbevel
  deriving DecidableEq, Repr

/-- Een tijdvak dat de verjaring verlengt, van en tot en met. -/
@[artikel "4:111"]
structure Verlengingstijdvak where
  oorzaak : Art4_111_Oorzaak
  van : Dag
  tot : Dag
  deriving DecidableEq, Repr

/-- Art. 4:111: de laatste dag van een termijn die op de dag na `begin_` begint en zonder verlenging op `einde` afloopt.
Elk tijdvak dat begint voordat de (al verlengde) termijn is afgelopen, telt met al zijn dagen na `begin_` mee. De
tijdvakken staan op volgorde en overlappen niet. -/
@[artikel "4:111" 1, artikel "4:111" 2]
def art4_111_verlengd (begin_ einde : Dag) (tijdvakken : List Verlengingstijdvak) : Dag :=
  tijdvakken.foldl (fun e t => if t.van ≤ e then e + (t.tot - max begin_ (t.van - 1)) else e) einde

/-- De feiten over de verjaring van één geldschuld. -/
@[artikel "4:104"]
structure Verjaringsfeiten where
  schuldeiser : Schuldeiser
  /-- De laatste dag van de voorgeschreven betalingstermijn. -/
  laatsteBetaaldag : Dag
  /-- Stuitingen, op volgorde. -/
  stuitingen : List (Stuitingswijze × Dag) := []
  /-- Verlengingen, op volgorde. -/
  verlengingen : List Verlengingstijdvak := []
  deriving DecidableEq, Repr

/-- Art. 4:111 geldt alleen voor een schuld aan een bestuursorgaan. -/
def Verjaringsfeiten.termijnVanaf (f : Verjaringsfeiten) (begin_ : Dag) : Dag :=
  let einde := termijnEinde begin_ 5
  if f.schuldeiser == .wederpartij then einde else art4_111_verlengd begin_ einde f.verlengingen

/-- Art. 4:104 lid 1, 4:110 lid 1 en 2, en 4:111: de laatste dag waarop de vordering nog niet is verjaard. Een geldige
stuiting voor het einde laat de dag erna een nieuwe termijn van vijf jaar beginnen; een stuiting daarna helpt niet.
Buiten deze berekening blijft de toegewezen eis (art. 4:110 lid 3), waarvoor art. 3:324 BW een eigen termijn geeft. -/
@[artikel "4:104" 1, artikel "4:110" 1, artikel "4:110" 2, artikel "4:111"]
def Verjaringsfeiten.laatsteDag (f : Verjaringsfeiten) : Dag :=
  f.stuitingen.foldl (fun einde (w, d) => if w.beschikbaar f.schuldeiser && decide (d ≤ einde) then f.termijnVanaf d
    else einde) (f.termijnVanaf f.laatsteBetaaldag)

/-- Art. 4:110 lid 3: na een eis die is toegewezen, geldt niet de termijn van vijf jaar maar die van art. 3:324 BW. -/
@[artikel "4:110" 3]
def art4_110_lid3_bwTermijn (stuitingDoorEis toegewezen : Bool) : Bool := stuitingDoorEis && toegewezen

/-- Art. 4:110 lid 3 en art. 3:324 BW: de laatste dag waarop de uitspraak nog ten uitvoer kan worden gelegd; `none` zolang er geen termijn loopt, zoals tijdens een hoger beroep. -/
@[artikel "4:110" 3]
def art4_110_lid3_laatsteDag (uitspraak : BurgerlijkWetboek.Tenuitvoerlegging) : Option Dag := uitspraak.laatsteDag

/-- **Een vonnis verlengt vijf jaar tot twintig.** -/
theorem art4_110_twintigJaar (d : Dag) : art4_110_lid3_laatsteDag { uitspraak := d } = some (termijnEinde d 20) := (BurgerlijkWetboek.art3_324_vonnis d).2.1

@[artikel "4:104" 1]
def Verjaringsfeiten.verjaard (f : Verjaringsfeiten) (nu : Dag) : Bool := decide (f.laatsteDag < nu)

/-- Betalen kon tot en met 1 maart 2018. Een aanmaning op 1 februari 2023 laat een nieuwe termijn lopen, tot en met
1 februari 2028. Dezelfde aanmaning op 2 maart 2023 komt een dag te laat. -/
example :
    let f (d : Datum) : Verjaringsfeiten :=
      { schuldeiser := .bestuursorgaan, laatsteBetaaldag := Datum.nr ⟨2018, 3, 1⟩
        stuitingen := [(.aanmaningOfDwangbevel, d.nr)] }
    Kalender.datumVan (f ⟨2023, 2, 1⟩).laatsteDag = ⟨2028, 2, 1⟩ ∧
      Kalender.datumVan (f ⟨2023, 3, 2⟩).laatsteDag = ⟨2023, 3, 1⟩ := by
  set_option maxRecDepth 8000 in decide

/-- **Alleen een daad van de schuldeiser die iets oplevert, stuit.** Een eis die mislukt, een beslag dat wordt ingetrokken en een beslag door een ander stuiten niet. -/
theorem art4_105_lid1_mislukt (op : Dag) : art4_105_lid1_stuit (.eis .mislukt) op = false ∧ art4_105_lid1_stuit (.eis .looptNog) op = true ∧ art4_105_lid1_stuit (.rechtsvervolging true false) op = true ∧ art4_105_lid1_stuit (.rechtsvervolging true true) op = false ∧ art4_105_lid1_stuit (.rechtsvervolging true false false) op = false ∧
    art4_105_lid1_stuit .erkenning op = false := by
  simp [art4_105_lid1_stuit, BurgerlijkWetboek.Stuitingshandeling.gevolg, BurgerlijkWetboek.Vervolgingsdaad.gevolg, BurgerlijkWetboek.Eisafloop.gevolg]

/-- Zonder stuiting of verlenging loopt de termijn vijf jaar. -/
theorem art4_104_vijfJaar (s : Schuldeiser) (d : Dag) :
    Verjaringsfeiten.laatsteDag { schuldeiser := s, laatsteBetaaldag := d } = termijnEinde d 5 := by
  cases s <;> rfl

/-- **De termijn begint de dag na de laatste betaaldag**: kon er tot en met 28 februari 2023 worden betaald, dan telt 29 februari 2028 nog mee. -/
theorem art4_104_schrikkeldag : Verjaringsfeiten.laatsteDag { schuldeiser := .bestuursorgaan, laatsteBetaaldag := Datum.nr ⟨2023, 2, 28⟩ } = Datum.nr ⟨2028, 2, 29⟩ := by decide +kernel

/-- Bevoegdheden die met de verjaring vervallen (art. 4:104 lid 2 en 4:108). -/
@[artikel "4:104" 2, artikel "4:108"]
inductive Incassobevoegdheid where
  | aanmanen | verrekenen | dwangbevel
  deriving DecidableEq, Repr

/-- Art. 4:104 lid 2, 4:108 en 4:109: na de verjaring kan een bestuursorgaan niets meer. Een burger die een recht tot
verrekening heeft, houdt dat. Andere bevoegdheden uit deze titel heeft hij niet; hij kan wel altijd aanmanen, maar dat
stuit dan niet meer. -/
@[artikel "4:104" 2, artikel "4:108", artikel "4:109"]
def Incassobevoegdheid.naVerjaring (s : Schuldeiser) : Incassobevoegdheid → Bool
  | .verrekenen => s == .wederpartij
  | .aanmanen | .dwangbevel => false

end Wetgeving.Awb
