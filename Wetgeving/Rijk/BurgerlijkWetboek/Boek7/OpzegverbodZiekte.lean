import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidWerknemer
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidZiekteloon
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagBegrippen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: niet opzeggen tijdens ziekte (art. 7:670 lid 1 en 11 en 7:670a lid 1)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De andere opzegverboden staan in `Opzegverboden.lean`. Art. 7:669 lid 3 onder b rekent met dezelfde termijn (`Ziekteverloop.termijnVerstreken`).

**Lezingen.**
1. *Twee jaren en zes weken.* Wat is verstreken, blijkt uit de dagen ongeschiktheid vóór de dag van opzegging. De twee jaren zijn zoveel dagen als er in de twee jaar vanaf de eerste ongeschikte dag zitten; een onderbreking of dagen die niet meetellen, schuiven het einde op. Zes weken zijn 42 dagen. Andere lezing: 104 weken, zoals in art. 7:629; dat scheelt twee of drie dagen (`art7_670_en_629_duur`).
2. *Zes weken na de AOW-leeftijd.* Wie al eerder ziek was, krijgt vanaf die leeftijd nog zes weken, maar niet meer dan twee jaren in totaal. De dag waarop hij de leeftijd bereikt, telt mee. Perioden die worden samengeteld, zijn samen één ongeschiktheid: begon de eerste voor de leeftijd, dan gelden de zes weken vanaf die datum, ook als de oorzaak
   intussen een andere is (zie lezing 4). Art. 7:629 lid 2 heeft dezelfde zin, maar is daar per oorzaak gelezen, zodat het loon eerder kan stoppen (`art7_670_en_629_aow`). Andere lezingen: net als daar begint een ziekte door iets nieuws pas op haar eigen eerste dag; of ook de weken van voor de leeftijd tellen voor de zes mee, zodat de werkgever meestal meteen kan opzeggen.
3. *Het totale tijdvak van twee jaren.* De verlenging van lid 11 werkt daarin niet door: zij geldt voor "de termijn van twee jaren, bedoeld in lid 1, onderdeel a". Andere lezing: wel.
4. *Dezelfde oorzaak.* De zin die begint met "tenzij" hoort bij ziekte rond het verlof, zoals art. 23 lid 3 WIA het uitschrijft. Bij een onderbreking van minder dan vier weken doet de oorzaak er niet toe. Andere lezing: ook dan telt een andere oorzaak niet mee.
5. *Dagen die niet meetellen.* Ongeschiktheid door zwangerschap vóór het verlof en ongeschiktheid tijdens het verlof tellen niet mee en vormen ook geen schakel tussen twee ziekteperioden. Ongeschiktheid door de zwangerschap of de bevalling na het verlof telt wel mee. Bij welke zwangerschap de klachten horen, is een feit dat de invoer noemt (`zwangerschapVoorVerlof` of `zwangerschapNaVerlof`); de regel leidt het niet af uit de data. Klachten van twee verschillende bevallingen hebben niet dezelfde oorzaak.
6. *Nadat het verzoek is ontvangen (onder b).* Vanaf de dag na de ontvangst. Het gaat om de ononderbroken ongeschiktheid van nu: het samentellen is alleen voor "de termijn, bedoeld in onderdeel a". Andere lezing: wie binnen vier weken opnieuw ziek wordt, was al ziek.
7. *Verlenging (lid 11).* De onderdelen a, b en c tellen bij elkaar op. Zolang de aanvraag nog niet is gedaan, loopt de vertraging door. Een verlenging hoort bij één tijdvak en geldt niet voor een latere ziekte, net als bij art. 7:629 lid 11.
8. *Zonder deugdelijke grond weigeren (7:670a lid 1).* De tekst zet alleen onderdeel a buiten toepassing, en dat is juist de uitzondering op het verbod. Bedoeld is het verbod zelf (`art7_670a_lid1_verkeerdOnderdeel`). Of de weigeraar de AOW-leeftijd heeft, volgt uit zijn ziekteverloop en de dag van opzegging, niet uit wat bij de weigering is ingevuld.

**Invoer.** De dag waarop de werknemer de AOW-leeftijd bereikt. De dagen van het zwangerschaps- en bevallingsverlof: de Wet arbeid en zorg staat niet in Lean. De uiterste dag voor de WIA-aanvraag en de tijdvakken die het UWV vaststelt. Of de werkgever de loonstop op tijd meldde, is een feit; `Herstelweigering.naLoonstop` neemt het over van de loonstop van art. 7:629 lid 3 en 7.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Verlof en ziekte in de tijd -/

/-- Het zwangerschaps- en bevallingsverlof rond één bevalling (art. 3:1 lid 2, 3 en 6 Wet arbeid en zorg). -/
@[artikel "7:670" 1, artikel "7:670" 2, artikel "7:670a" 2, artikel "7:670a" 3]
structure Kraamverlof where
  /-- De eerste dag van het zwangerschapsverlof. -/
  van : Dag
  /-- De dag van de bevalling: de laatste dag van het zwangerschapsverlof. -/
  bevallen : Option Dag := none
  /-- De laatste dag van het bevallingsverlof; `none`: nog niet bekend. -/
  totEnMet : Option Dag := none
  /-- Het deel van het bevallingsverlof dat na opdeling later is opgenomen: per tijdvak de eerste en de laatste dag. -/
  later : List (Dag × Dag) := []
  deriving DecidableEq, Repr

/-- Geniet de werkneemster op dag `op` zwangerschaps- of bevallingsverlof? -/
@[artikel "7:670" 1, artikel "7:670a" 2, artikel "7:670a" 3]
def Kraamverlof.geniet (v : Kraamverlof) (op : Dag) : Bool :=
  (decide (v.van ≤ op) && v.totEnMet.all (op ≤ ·)) || v.later.any fun (a, b) => decide (a ≤ op) && decide (op ≤ b)

/-- Geniet zij op dag `op` bevallingsverlof? Dat begint op de dag na de bevalling. -/
@[artikel "7:670" 2]
def Kraamverlof.genietBevallingsverlof (v : Kraamverlof) (op : Dag) : Bool := v.bevallen.any (· < op) && v.geniet op

/-- De tijdvakken van het verlof tot en met dag `op`. -/
@[artikel "7:670" 1]
def Kraamverlof.tijdvakken (v : Kraamverlof) (op : Dag) : List (Dag × Dag) := (v.van, v.totEnMet.getD (max v.van op)) :: v.later

/-- Waardoor iemand ongeschikt is tot werken, voor zover art. 7:670 lid 1 en 2 dat onderscheidt. -/
@[artikel "7:670" 1, artikel "7:670" 2]
inductive Ongeschiktheidsoorzaak where
  /-- "ten gevolge van zwangerschap voorafgaand aan het zwangerschapsverlof": door een zwangerschap waarvan het verlof nog moet komen, ook als dat nog geen datum heeft, of waarvan de bevalling nog moet komen terwijl het verlof al loopt. Ziekte die na de bevalling begint, ook tijdens het bevallingsverlof, is `zwangerschapNaVerlof`, tenzij zij van een nieuwe zwangerschap komt. Loopt de ziekte door tot na dat verlof, dan rekent `Ziektestuk.knip` haar vanaf dan zelf bij `zwangerschapNaVerlof`. -/
  | zwangerschapVoorVerlof
  /-- Door een zwangerschap die al met een bevalling of met verlof is geëindigd, ook als de ziekte na de bevalling en nog tijdens het verlof begint: zij "haar oorzaak vindt in de bevalling of de daaraan voorafgaande zwangerschap". `verlofVan`: de eerste dag van dat verlof (`Kraamverlof.van`), zodat blijkt om welke bevalling het gaat. -/
  | zwangerschapNaVerlof (verlofVan : Dag)
  /-- Iets anders. Hetzelfde nummer: zij kan redelijkerwijs geacht worden voort te vloeien uit dezelfde oorzaak. -/
  | ander (nummer : Nat)
  deriving DecidableEq, Repr

/-- Een ononderbroken tijd waarin de werknemer "ongeschikt is tot het verrichten van zijn arbeid wegens ziekte". -/
@[artikel "7:670" 1]
structure Ongeschiktheidsperiode where
  van : Dag
  /-- De laatste dag; `none`: zij duurt voort. -/
  totEnMet : Option Dag := none
  oorzaak : Ongeschiktheidsoorzaak := .ander 0
  deriving DecidableEq, Repr

/-- De aanvraag van een WIA-uitkering (art. 7:670 lid 11 onder a met art. 64 lid 1 WIA). -/
@[artikel "7:670" 11]
structure WiaAanvraagverloop where
  /-- De eerste dag van de ziekte waar het om gaat, zoals bij `Ziekteverlenging.eersteDag`. -/
  eersteDag : Dag
  /-- Tot en met welke dag de aanvraag volgens art. 64 WIA kon worden gedaan. -/
  uiterlijk : Dag
  /-- De dag waarop zij is gedaan; `none`: nog niet. -/
  gedaan : Option Dag := none
  deriving DecidableEq, Repr

vereist WetWerkEnInkomenNaarArbeidsvermogen art "64" lid 3 voor WiaAanvraagverloop omdat "art. 7:670 lid 11 onder a: wanneer de aanvraag uiterlijk moet worden gedaan"

/-- Art. 7:670 lid 11 onder a: de verlenging "met de duur van de vertraging", zoals het er op dag `op` voor staat. -/
@[artikel "7:670" 11]
def WiaAanvraagverloop.verlenging (a : WiaAanvraagverloop) (op : Dag) : Ziekteverlenging := { eersteDag := a.eersteDag, lateAanvraag := a.gedaan.elim op (min op) - a.uiterlijk }

/-- Het ziekteverloop van een werknemer. De perioden en de verloven staan op volgorde; de perioden overlappen niet. -/
@[artikel "7:670" 1, artikel "7:670" 11]
structure Ziekteverloop where
  perioden : List Ongeschiktheidsperiode := []
  verloven : List Kraamverlof := []
  /-- De dag waarop hij de AOW-leeftijd bereikt of bereikte; `none`: voorlopig niet. -/
  aow : Option Dag := none
  /-- Lid 11: de verlengingen, elk voor een tijdvak; het type is dat van art. 7:629 lid 11, dat dezelfde verlengingen noemt. -/
  verlengingen : List Ziekteverlenging := []
  /-- Lid 11 onder a: de aanvragen; een vertraging hoeft dan niet ook bij `verlengingen` te staan. -/
  aanvragen : List WiaAanvraagverloop := []
  deriving DecidableEq, Repr

vereist WetWerkEnInkomenNaarArbeidsvermogen art "24" lid 1 voor Ziekteverloop omdat "art. 7:670 lid 11 onder c: het verlengde tijdvak op gezamenlijk verzoek"
vereist WetWerkEnInkomenNaarArbeidsvermogen art "25" lid 9 voor Ziekteverloop omdat "art. 7:670 lid 11 onder c: het verlengde tijdvak als de werkgever tekortschoot"
vereist WetOpDeArbeidsongeschiktheidsverzekering art "19" lid 7 voor Ziekteverloop omdat "art. 7:670 lid 11 onder b: de verlengde wachttijd"
vereist WetOpDeArbeidsongeschiktheidsverzekering art "71a" lid 9 voor Ziekteverloop omdat "art. 7:670 lid 11 onder c: het tijdvak als de werkgever tekortschoot"
vereist AlgemeneOuderdomswet art "7a" lid 1 voor Ziekteverloop omdat "art. 7:670 lid 1 onder a: de pensioengerechtigde leeftijd"

/-! ## Perioden samentellen (art. 7:670 lid 1, derde en vierde zin) -/

/-- Een deel van een ziekteperiode dat helemaal binnen of helemaal buiten het verlof valt. -/
@[artikel "7:670" 1]
structure Ziektestuk where
  van : Dag
  tot : Dag
  oorzaak : Ongeschiktheidsoorzaak
  /-- Wordt het "in aanmerking genomen"? -/
  telt : Bool
  deriving DecidableEq, Repr

/-- Het verlof waar ongeschiktheid door zwangerschap die op dag `van` begon, bij hoort: het eerste waarvan de bevalling dan nog niet voorbij is. Begint de ziekte na de bevalling, dan hoort zij bij een volgend verlof, ook als dit verlof nog loopt. Is de dag van de bevalling onbekend, dan telt het eerste deel van het verlof, en is ook het einde daarvan onbekend, dan loopt het door. `none`: het verlof is nog niet bekend. -/
@[artikel "7:670" 1]
def Ziekteverloop.komendVerlof (z : Ziekteverloop) (van : Dag) : Option Dag := (z.verloven.find? fun v => (v.bevallen.or v.totEnMet).all (van ≤ ·)).map (·.van)

/-- Het verlof in de vorm die art. 7:629 gebruikt. -/
@[artikel "7:670" 1, artikel "7:629" 10]
def Ziekteverloop.verlofVoorLoon (z : Ziekteverloop) (op : Dag) : List Geboorteverlof := (z.verloven.flatMap (·.tijdvakken op)).map fun (a, b) => ⟨a, b⟩

/-- Art. 7:670 lid 1, vierde zin: de perioden van verlof, waarbij delen die direct op elkaar aansluiten samen één periode zijn, net als bij art. 7:629 lid 10. -/
@[artikel "7:670" 1]
def Ziekteverloop.verlofperioden (z : Ziekteverloop) (op : Dag) : List (Dag × Dag) := (aaneengeslotenVerlof (z.verlofVoorLoon op)).map fun v => (v.van, v.totEnMet)

/-- Art. 7:670 lid 1, derde zin: knip een stuk langs de tijdvakken van verlof. Wat tijdens verlof valt, telt niet; ongeschiktheid door zwangerschap die na het verlof doorloopt, heet vanaf dan `zwangerschapNaVerlof`, met de eerste dag van dat verlof. `eigen`: de eerste dag van het verlof dat bij die zwangerschap hoort; een later deel van een eerder verlof verandert de oorzaak niet. -/
@[artikel "7:670" 1]
def Ziektestuk.knip (eigen : Option Dag) : List (Dag × Dag) → Ziektestuk → List Ziektestuk
  | [], s => [s]
  | (a, b) :: rest, s =>
    if s.tot < a || b < s.van then Ziektestuk.knip eigen rest s else
      (if s.van < a then Ziektestuk.knip eigen rest { s with tot := a - 1 } else []) ++
      { s with van := max a s.van, tot := min b s.tot, telt := false } ::
      (if b < s.tot then
        let oorzaak := if s.oorzaak == .zwangerschapVoorVerlof && eigen == some a then .zwangerschapNaVerlof a else s.oorzaak
        Ziektestuk.knip eigen rest { s with van := b + 1, telt := oorzaak != .zwangerschapVoorVerlof, oorzaak := oorzaak } else [])

/-- De ziekte tot en met dag `op`, in stukken. -/
@[artikel "7:670" 1]
def Ziekteverloop.stukken (z : Ziekteverloop) (op : Dag) : List Ziektestuk :=
  (z.perioden.filter (·.van ≤ op)).flatMap fun p =>
    Ziektestuk.knip (z.komendVerlof p.van) (z.verloven.flatMap (·.tijdvakken op)) ⟨p.van, min op (p.totEnMet.getD op), p.oorzaak, p.oorzaak != .zwangerschapVoorVerlof⟩

/-- "een onderbreking van minder dan vier weken": hoogstens zoveel dagen ertussen. -/
@[artikel "7:670" 1]
def langsteZiekteonderbreking : Nat := 27

/-- Art. 7:670 lid 1, vierde zin: worden deze twee stukken samengeteld? Bij een korte onderbreking altijd; rond het verlof alleen als zij er direct op aansluiten en uit dezelfde oorzaak komen. -/
@[artikel "7:670" 1]
def Ziektestuk.sluitAan (verlof : List (Dag × Dag)) (eerder later : Ziektestuk) : Bool :=
  decide (later.van ≤ eerder.tot + 1 + langsteZiekteonderbreking) ||
    (eerder.oorzaak == later.oorzaak && verlof.any fun (a, b) => eerder.tot + 1 == a && b + 1 == later.van)

/-- De samengetelde ongeschiktheid waarin de werknemer op dag `op` zit, met als laatste het stuk van die dag. Leeg: hij is dan niet ongeschikt. -/
@[artikel "7:670" 1]
def Ziekteverloop.reeks (z : Ziekteverloop) (op : Dag) : List Ziektestuk :=
  let stukken := z.stukken op
  match stukken.find? (·.tot == op) with
  | none => []
  | some nu => (stukken.filter fun s => s.telt && decide (s.tot < nu.van)).foldr
      (fun s rij => if rij.head?.any (s.sluitAan (z.verlofperioden op)) then s :: rij else rij) [nu]

/-- Het aantal dagen dat meetelt, vanaf dag `vanaf` en vóór dag `op`. -/
@[artikel "7:670" 1]
def geteldeZiektedagen (reeks : List Ziektestuk) (vanaf op : Dag) : Nat :=
  ((reeks.filter (·.telt)).map fun s => min (s.tot + 1) op - max vanaf s.van).sum

/-- Hoeveel dagen twee jaren duren die op dag `van` beginnen. -/
@[artikel "7:670" 1]
def tweeJarenInDagen (van : Dag) : Nat := termijnEinde (van - 1) 2 + 1 - van

/-- Art. 7:670 lid 1 onder a: "zes weken". -/
@[artikel "7:670" 1]
def zesWekenInDagen : Nat := 42

/-- Hoeveel dagen ongeschiktheid op dag `op` voorbij zijn. -/
@[artikel "7:670" 1]
def Ziekteverloop.ziektedagen (z : Ziekteverloop) (op : Dag) : Nat := geteldeZiektedagen (z.reeks op) 0 op

/-- Art. 7:670 lid 11: met hoeveel dagen de twee jaren zijn verlengd waarin dag `op` valt. Een verlenging hoort bij het tijdvak met de eerste ziektedag op of na `eersteDag`. -/
@[artikel "7:670" 11]
def Ziekteverloop.verlengd (z : Ziekteverloop) (op : Dag) : Nat :=
  (((z.verlengingen ++ z.aanvragen.map (·.verlenging op)).filter fun v => ((z.stukken op).find? fun s => s.telt && decide (v.eersteDag ≤ s.tot)).any (z.reeks op).contains).map (·.dagen)).sum

/-- De eerste dag van de ononderbroken ongeschiktheid van dag `op`; `none`: hij is dan niet ongeschikt. -/
@[artikel "7:670" 1]
def Ziekteverloop.aanvang (z : Ziekteverloop) (op : Dag) : Option Dag :=
  (z.perioden.filter (·.van ≤ op)).foldr (fun p d => match d with
    | none => if p.totEnMet.all (op ≤ ·) then some p.van else none
    | some d => if p.totEnMet == some (d - 1) then some p.van else some d) none

/-- Art. 7:670 lid 1 onder a, tweede zin, en lid 11: heeft de ongeschiktheid van dag `op` lang genoeg geduurd? Ook "de periode, bedoeld in artikel 670, leden 1 en 11", van art. 7:669 lid 3 onder b. -/
@[artikel "7:670" 1, artikel "7:670" 11, artikel "7:669" 3]
def Ziekteverloop.termijnVerstreken (z : Ziekteverloop) (op : Dag) : Bool :=
  let reeks := z.reeks op
  match reeks.head? with
  | none => false
  | some eerste =>
    let totaal := z.ziektedagen op
    let tweeJaar := tweeJarenInDagen eerste.van
    match z.aow.filter (· ≤ op) with
    | none => decide (tweeJaar + z.verlengd op ≤ totaal)
    | some aow =>
      if eerste.van < aow then decide (zesWekenInDagen ≤ geteldeZiektedagen reeks aow op) || decide (tweeJaar ≤ totaal)
      else decide (zesWekenInDagen ≤ totaal)

/-! ## Het verbod (art. 7:670 lid 1) -/

/-- Begon de ongeschiktheid van dag `op` "nadat" een verzoek is ontvangen? Bij art. 7:670 lid 1 onder b het verzoek om toestemming aan het UWV of de commissie. `none`: er is geen verzoek. -/
@[artikel "7:670" 1]
def Ziekteverloop.begonnenNa (z : Ziekteverloop) (op : Dag) (ontvangen : Option Dag) : Bool := (z.aanvang op).any fun a => ontvangen.any (· < a)

/-- Art. 7:670 lid 1: kan de werkgever op dag `op` niet opzeggen wegens de ongeschiktheid van de werknemer? `verzoekOntvangen`: de dag waarop het UWV of de commissie het verzoek om toestemming kreeg. -/
@[artikel "7:670" 1]
def art7_670_lid1_verbod (z : Ziekteverloop) (op : Dag) (verzoekOntvangen : Option Dag) : Bool :=
  (z.aanvang op).isSome && !z.termijnVerstreken op && !z.begonnenNa op verzoekOntvangen

/-- Iemand die vanaf `van` ziek is. -/
def voorbeeldZiek (van : Datum) : Ziekteverloop := { perioden := [{ van := van.nr }] }

/-- **Wie op 1 januari 2024 ziek werd, is tot en met 31 december 2025 beschermd.** Wie niet ziek is of al beter is, heeft deze bescherming niet. Een schrikkeldag als eerste ziektedag maakt geen verschil: de twee jaren lopen dan tot en met 28 februari. -/
theorem art7_670_lid1_tweeJaren : let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    v (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2024, 1, 1⟩ = true ∧ v (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2025, 12, 31⟩ = true ∧ v (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2026, 1, 1⟩ = false ∧ v (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2023, 12, 31⟩ = false ∧
    v (voorbeeldZiek ⟨2024, 2, 29⟩) ⟨2026, 2, 28⟩ = true ∧ v (voorbeeldZiek ⟨2024, 2, 29⟩) ⟨2026, 3, 1⟩ = false ∧ v {} ⟨2026, 1, 1⟩ = false ∧
    v { perioden := [{ van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 1, 31⟩) }] } ⟨2026, 1, 31⟩ = true ∧ v { perioden := [{ van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 1, 31⟩) }] } ⟨2026, 2, 1⟩ = false := by decide +kernel

/-- **Ziek worden nadat de ontslagaanvraag binnen is, helpt niet.** Op dezelfde dag ziek worden wel. Dat geldt ook als hij kort daarvoor al ziek was geweest: samentellen is alleen voor de twee jaren. Loopt de ziekte van voor de aanvraag door met een andere oorzaak, dan begon zij eerder. -/
theorem art7_670_lid1_naAanvraag : let v (z : Ziekteverloop) (ontvangen : Datum) := art7_670_lid1_verbod z (Datum.nr ⟨2026, 7, 1⟩) (some ontvangen.nr)
    let weer (o : Ongeschiktheidsoorzaak) (van : Datum) : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2026, 5, 1⟩, totEnMet := some (Datum.nr ⟨2026, 5, 31⟩) }, { van := van.nr, oorzaak := o }] }
    v (voorbeeldZiek ⟨2026, 6, 10⟩) ⟨2026, 6, 9⟩ = false ∧ v (voorbeeldZiek ⟨2026, 6, 10⟩) ⟨2026, 6, 10⟩ = true ∧ v (weer (.ander 0) ⟨2026, 6, 10⟩) ⟨2026, 6, 5⟩ = false ∧ v (weer (.ander 1) ⟨2026, 6, 1⟩) ⟨2026, 5, 20⟩ = true := by decide +kernel

/-- **Na de AOW-leeftijd is het opzegverbod zes weken.** Wie al ziek was, houdt vanaf die dag nog zes weken, maar nooit meer dan twee jaren in totaal. Wie pas daarna ziek wordt, heeft alleen zes weken. -/
theorem art7_670_lid1_aow : let v (ziek aow op : Datum) := art7_670_lid1_verbod { voorbeeldZiek ziek with aow := some aow.nr } op.nr none
    v ⟨2026, 3, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 7, 12⟩ = true ∧ v ⟨2026, 3, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 7, 13⟩ = false ∧
    v ⟨2024, 7, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 6, 30⟩ = true ∧ v ⟨2024, 7, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 7, 1⟩ = false ∧
    v ⟨2026, 8, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 9, 11⟩ = true ∧ v ⟨2026, 8, 1⟩ ⟨2026, 6, 1⟩ ⟨2026, 9, 12⟩ = false ∧
    v ⟨2026, 3, 1⟩ ⟨2027, 1, 1⟩ ⟨2026, 7, 13⟩ = true := by decide +kernel

/-- Twee perioden van ziekte: van 1 januari 2024 tot en met 30 juni 2024, en opnieuw vanaf `weer` met oorzaak `o`. -/
def voorbeeldTweemaalZiek (weer : Datum) (o : Ongeschiktheidsoorzaak) : Ziekteverloop :=
  { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, totEnMet := some (Datum.nr ⟨2024, 6, 30⟩) }, { van := weer.nr, oorzaak := o }] }

/-- **Een kleine vier weken beter zijn breekt de twee jaren niet, maar schuift ze op.** Met 27 dagen ertussen eindigen zij 27 dagen later, welke ziekte het ook is. Met 28 dagen ertussen begint de telling opnieuw. -/
theorem art7_670_lid1_onderbreking : let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    v (voorbeeldTweemaalZiek ⟨2024, 7, 28⟩ (.ander 1)) ⟨2026, 1, 27⟩ = true ∧ v (voorbeeldTweemaalZiek ⟨2024, 7, 28⟩ (.ander 1)) ⟨2026, 1, 28⟩ = false ∧
    v (voorbeeldTweemaalZiek ⟨2024, 7, 29⟩ (.ander 0)) ⟨2026, 1, 29⟩ = true ∧ v (voorbeeldTweemaalZiek ⟨2024, 7, 29⟩ (.ander 0)) ⟨2026, 7, 28⟩ = true ∧ v (voorbeeldTweemaalZiek ⟨2024, 7, 29⟩ (.ander 0)) ⟨2026, 7, 29⟩ = false := by decide +kernel

/-- Een werkneemster die ziek is van 1 januari tot en met `tot` 2024, met verlof van 1 april tot en met 21 juli en een bevalling op 12 mei, en die na het verlof weer ziek is vanaf `weer` door oorzaak `o`. -/
def voorbeeldZiekRondVerlof (tot weer : Datum) (o : Ongeschiktheidsoorzaak) : Ziekteverloop :=
  { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, totEnMet := some tot.nr }, { van := weer.nr, oorzaak := o }], verloven := [{ van := Datum.nr ⟨2024, 4, 1⟩, bevallen := some (Datum.nr ⟨2024, 5, 12⟩), totEnMet := some (Datum.nr ⟨2024, 7, 21⟩) }] }

/-- **Sluit ziekte door dezelfde oorzaak precies aan op het verlof, dan tellen de maanden van ervoor mee, maar het verlof zelf niet.** De twee jaren eindigen dan 112 dagen later: zo lang duurde het verlof. Bij een andere oorzaak, of met een dag ertussen, begint de telling na het verlof. -/
theorem art7_670_lid1_rondVerlof : let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    let z := voorbeeldZiekRondVerlof ⟨2024, 3, 31⟩ ⟨2024, 7, 22⟩
    v (z (.ander 0)) ⟨2026, 4, 22⟩ = true ∧ v (z (.ander 0)) ⟨2026, 4, 23⟩ = false ∧ v (z (.ander 1)) ⟨2026, 7, 21⟩ = true ∧ v (z (.ander 1)) ⟨2026, 7, 22⟩ = false ∧
    v (voorbeeldZiekRondVerlof ⟨2024, 3, 30⟩ ⟨2024, 7, 22⟩ (.ander 0)) ⟨2026, 4, 23⟩ = true ∧ v (voorbeeldZiekRondVerlof ⟨2024, 3, 31⟩ ⟨2024, 7, 23⟩ (.ander 0)) ⟨2026, 4, 24⟩ = true := by decide +kernel

/-- **Ziek door de zwangerschap telt vóór het verlof niet mee, ziek door de bevalling na het verlof wel.** Wie aan één stuk ziek is, van vóór tot na het verlof, heeft vanaf de dag na het verlof nog twee jaren. Was het geen zwangerschapsklacht, dan vallen alleen de dagen van het verlof weg, ook als dat is opgedeeld. -/
theorem art7_670_lid1_zwangerschap : let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    let verlof : Kraamverlof := { van := Datum.nr ⟨2024, 4, 1⟩, bevallen := some (Datum.nr ⟨2024, 5, 12⟩), totEnMet := some (Datum.nr ⟨2024, 7, 21⟩) }
    let z (o : Ongeschiktheidsoorzaak) (l : List (Dag × Dag)) : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, oorzaak := o }], verloven := [{ verlof with later := l }] }
    v (z .zwangerschapVoorVerlof []) ⟨2026, 7, 21⟩ = true ∧ v (z .zwangerschapVoorVerlof []) ⟨2026, 7, 22⟩ = false ∧ v (z (.ander 0) []) ⟨2026, 4, 22⟩ = true ∧ v (z (.ander 0) []) ⟨2026, 4, 23⟩ = false ∧
    v (z (.ander 0) [(Datum.nr ⟨2024, 9, 1⟩, Datum.nr ⟨2024, 9, 10⟩)]) ⟨2026, 5, 2⟩ = true ∧ v (z (.ander 0) [(Datum.nr ⟨2024, 9, 1⟩, Datum.nr ⟨2024, 9, 10⟩)]) ⟨2026, 5, 3⟩ = false := by decide +kernel

/-- **Klachten van een zwangerschap die al met verlof is geëindigd, geven twee jaren bescherming en niet meer, ook als er later weer een verlof komt.** Horen de klachten bij het komende verlof, dan tellen zij niet mee, ook als de datum van dat verlof nog niet bekend is. -/
theorem art7_670_lid1_zwangerNaVerlof : let verlof : Kraamverlof := { van := Datum.nr ⟨2024, 4, 1⟩, bevallen := some (Datum.nr ⟨2024, 5, 12⟩), totEnMet := some (Datum.nr ⟨2024, 7, 21⟩) }
    let v (o : Ongeschiktheidsoorzaak) (l : List Kraamverlof) (op : Datum) := art7_670_lid1_verbod { perioden := [{ van := Datum.nr ⟨2024, 7, 22⟩, oorzaak := o }], verloven := verlof :: l } op.nr none
    v (.zwangerschapNaVerlof (Datum.nr ⟨2024, 4, 1⟩)) [] ⟨2026, 7, 21⟩ = true ∧ v (.zwangerschapNaVerlof (Datum.nr ⟨2024, 4, 1⟩)) [] ⟨2026, 7, 22⟩ = false ∧ v (.zwangerschapNaVerlof (Datum.nr ⟨2024, 4, 1⟩)) [{ van := Datum.nr ⟨2026, 9, 1⟩ }] ⟨2026, 7, 21⟩ = true ∧ v (.zwangerschapNaVerlof (Datum.nr ⟨2024, 4, 1⟩)) [{ van := Datum.nr ⟨2026, 9, 1⟩ }] ⟨2026, 7, 22⟩ = false ∧
    v .zwangerschapVoorVerlof [] ⟨2026, 7, 22⟩ = true ∧ v .zwangerschapVoorVerlof [{ van := Datum.nr ⟨2026, 9, 1⟩ }] ⟨2026, 7, 22⟩ = true := by decide +kernel

/-- **Zwangerschapsklachten van vier weken breken een oudere ziekte af, want zij tellen zelf niet mee.** Duren zij 27 dagen, dan loopt de oude telling door. -/
theorem art7_670_lid1_geenSchakel : let z (weer : Datum) : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, totEnMet := some (Datum.nr ⟨2024, 6, 30⟩) }, { van := Datum.nr ⟨2024, 7, 1⟩, totEnMet := some (weer.nr - 1), oorzaak := .zwangerschapVoorVerlof }, { van := weer.nr }] }
    ((z ⟨2024, 7, 28⟩).reeks (Datum.nr ⟨2024, 12, 1⟩)).length = 2 ∧ ((z ⟨2024, 7, 29⟩).reeks (Datum.nr ⟨2024, 12, 1⟩)).length = 1 ∧
    geteldeZiektedagen ((z ⟨2024, 7, 28⟩).reeks (Datum.nr ⟨2024, 7, 20⟩)) 0 (Datum.nr ⟨2024, 7, 20⟩) = 182 ∧ art7_670_lid1_verbod (z ⟨2024, 7, 28⟩) (Datum.nr ⟨2024, 7, 20⟩) none = true := by decide +kernel

/-- **De eerste en de laatste dag van het verlof horen bij het verlof.** Van een ziekte van dag 5 tot en met 25 blijven bij verlof van dag 10 tot en met 20 de dagen 5 tot en met 9 en 21 tot en met 25 over. Is het einde van het verlof nog niet bekend, dan loopt het door. -/
theorem Ziektestuk.knip_grenzen : let k (v t : Dag) := (Ziektestuk.knip none [(10, 20)] ⟨v, t, .ander 0, true⟩).map fun s => (s.van, s.tot, s.telt)
    k 5 25 = [(5, 9, true), (10, 20, false), (21, 25, true)] ∧ k 5 10 = [(5, 9, true), (10, 10, false)] ∧ k 20 25 = [(20, 20, false), (21, 25, true)] ∧ k 10 20 = [(10, 20, false)] ∧ k 15 25 = [(15, 20, false), (21, 25, true)] ∧
    k 5 9 = [(5, 9, true)] ∧ k 21 25 = [(21, 25, true)] ∧ ({ van := 10 } : Kraamverlof).tijdvakken 15 = [(10, 15)] := by decide

/-- **Wie niet ziek is, heeft geen ziekteverloop om op te bouwen**: de termijn is dan niet verstreken en er begon ook niets na een verzoek. Op de eerste ziektedag begint de reeks. -/
theorem Ziekteverloop.nietZiek (op : Dag) (v : Option Dag) : ({} : Ziekteverloop).termijnVerstreken op = false ∧ ({} : Ziekteverloop).begonnenNa op v = false ∧
    ((voorbeeldZiek ⟨2026, 1, 1⟩).reeks (Datum.nr ⟨2026, 1, 1⟩)).length = 1 := ⟨rfl, rfl, by decide +kernel⟩

/-- **Het verlof begint bij `van` en het bevallingsverlof op de dag na de bevalling.** Zolang er geen kind is, is er geen bevallingsverlof, en zolang het einde onbekend is, loopt het verlof door. Na opdeling is er ook tijdens het latere deel verlof. -/
theorem Kraamverlof.dagen : let v : Kraamverlof := { van := 10, bevallen := some 20, totEnMet := some 30, later := [(40, 45)] }
    [9, 10, 20, 21, 30, 31, 39, 40, 45, 46].map v.geniet = [false, true, true, true, true, false, false, true, true, false] ∧
    [10, 20, 21, 30, 31, 40, 45, 46].map v.genietBevallingsverlof = [false, false, true, true, false, true, true, false] ∧
    ({ van := 10 } : Kraamverlof).genietBevallingsverlof 99 = false ∧ ({ van := 10 } : Kraamverlof).geniet 99 = true ∧ { v with later := [] }.geniet 31 = false := by decide

/-- **Ziek van de tweede bevalling is iets anders dan ziek van de eerste.** Zij was na haar eerste verlof ziek tot aan het tweede, en is dat erna weer. Komt dat door de tweede bevalling, dan begint de termijn na het tweede verlof opnieuw: twee jaren, tot en met 20 september 2027. Is het nog steeds de eerste, dan tellen
de 314 dagen van ervoor mee. Werd zij voor het tweede verlof ziek door die zwangerschap en loopt dat erna door, dan is het ook de tweede. -/
theorem art7_670_lid1_tweeBevallingen : let een := Datum.nr ⟨2024, 4, 1⟩; let twee := Datum.nr ⟨2025, 6, 1⟩
    let verloven : List Kraamverlof := [{ van := een, bevallen := some (Datum.nr ⟨2024, 5, 12⟩), totEnMet := some (Datum.nr ⟨2024, 7, 21⟩) }, { van := twee, bevallen := some (Datum.nr ⟨2025, 7, 12⟩), totEnMet := some (Datum.nr ⟨2025, 9, 20⟩) }]
    let eerst : Ongeschiktheidsperiode := { van := Datum.nr ⟨2024, 7, 22⟩, totEnMet := some (Datum.nr ⟨2025, 5, 31⟩), oorzaak := .zwangerschapNaVerlof een }
    let v (o : Ongeschiktheidsoorzaak) (op : Datum) := art7_670_lid1_verbod { perioden := [eerst, { van := Datum.nr ⟨2025, 9, 21⟩, oorzaak := o }], verloven := verloven } op.nr none
    v (.zwangerschapNaVerlof twee) ⟨2027, 9, 20⟩ = true ∧ v (.zwangerschapNaVerlof twee) ⟨2027, 9, 21⟩ = false ∧ v (.zwangerschapNaVerlof een) ⟨2026, 11, 10⟩ = true ∧ v (.zwangerschapNaVerlof een) ⟨2026, 11, 11⟩ = false ∧
    (({ perioden := [{ van := Datum.nr ⟨2025, 5, 1⟩, oorzaak := .zwangerschapVoorVerlof }], verloven := verloven } : Ziekteverloop).reeks (Datum.nr ⟨2025, 10, 1⟩)).map (·.oorzaak) = [.zwangerschapNaVerlof twee] := by decide +kernel

/-! ## Naast het loon bij ziekte (art. 7:629 lid 2 en 10) -/

/-- De oorzaak als nummer, zoals art. 7:629 die in Lean heeft. -/
@[artikel "7:670" 1, artikel "7:629" 10]
def Ongeschiktheidsoorzaak.nummer : Ongeschiktheidsoorzaak → Nat
  | .zwangerschapVoorVerlof => 0
  | .zwangerschapNaVerlof verlofVan => 2 * verlofVan + 1
  | .ander n => 2 * n + 2

/-- De oorzaak zoals art. 7:629 haar ziet: klachten van dezelfde zwangerschap voor en na het verlof zijn daar één oorzaak. -/
@[artikel "7:670" 1, artikel "7:629" 10]
def Ziekteverloop.oorzaakVoorLoon (z : Ziekteverloop) (p : Ongeschiktheidsperiode) : Ongeschiktheidsoorzaak :=
  if p.oorzaak == .zwangerschapVoorVerlof then (z.komendVerlof p.van).elim .zwangerschapVoorVerlof .zwangerschapNaVerlof else p.oorzaak

/-- **Twee oorzaken krijgen alleen hetzelfde nummer als zij dezelfde zijn.** Zo kan de vertaling naar art. 7:629 geen ziekten samenvoegen. -/
theorem Ongeschiktheidsoorzaak.nummer_uniek (a b : Ongeschiktheidsoorzaak) : a.nummer = b.nummer ↔ a = b := by
  have nul (d : Nat) : ¬ 0 = 2 * d + 1 := by omega
  have nul' (n : Nat) : ¬ 0 = 2 * n + 2 := by omega
  have oneven (d n : Nat) : ¬ 2 * d + 1 = 2 * n + 2 := by omega
  have gelijk (d e : Nat) : 2 * d + 1 = 2 * e + 1 ↔ d = e := by omega
  have gelijk' (d e : Nat) : 2 * d + 2 = 2 * e + 2 ↔ d = e := by omega
  cases a <;> cases b <;> simp only [Ongeschiktheidsoorzaak.nummer, reduceCtorEq, iff_false, Ongeschiktheidsoorzaak.zwangerschapNaVerlof.injEq, Ongeschiktheidsoorzaak.ander.injEq] <;>
    first | exact nul _ | exact nul' _ | exact gelijk _ _ | exact gelijk' _ _ | exact oneven _ _ | exact fun h => nul _ h.symm | exact fun h => nul' _ h.symm | exact fun h => oneven _ _ h.symm

/-- De ziekteperioden van dit verloop zoals art. 7:629 ze ziet, tot en met dag `op`. -/
@[artikel "7:670" 1, artikel "7:629" 10]
def Ziekteverloop.voorLoon (z : Ziekteverloop) (op : Dag) : List Ziekteperiode := z.perioden.map fun p => { van := p.van, totEnMet := p.totEnMet.getD (max p.van op), oorzaak := (z.oorzaakVoorLoon p).nummer }

/-- Hoeveel dagen op dag `op` voorbij zijn volgens de telling van art. 7:629 lid 10. -/
@[artikel "7:670" 1, artikel "7:629" 10]
def Ziekteverloop.dagenVoorLoon (z : Ziekteverloop) (op : Dag) : Nat := ziektedagenVoor (samengeteldePerioden (z.verlofVoorLoon op) (z.voorLoon op) op) op

/-- **Zonder verlof tellen het loon bij ziekte en het opzegverbod twee ziekteperioden gelijk**, hoe lang de onderbreking ook is en wat de oorzaken ook zijn. Is hij op of voor de 28e dag na zijn eerste ziekte weer ziek, dan tellen de dagen van ervoor mee. -/
theorem art7_670_en_629_onderbreking (a b c op m n : Nat) (h1 : a ≤ b) (h2 : b < c) (h3 : c ≤ op) : let z : Ziekteverloop := { perioden := [{ van := a, totEnMet := some b, oorzaak := .ander m }, { van := c, oorzaak := .ander n }] }
    z.ziektedagen op = z.dagenVoorLoon op ∧ z.ziektedagen op = if c ≤ b + 28 then b + 1 - a + (op - c) else op - c := by
  have e1 : a ≤ op := by omega
  have e2 : ¬ b = op := by omega
  have e3 : min op b = b := by omega
  have e4 : ¬ op < c := by omega
  have e5 : min (b + 1) op = b + 1 := by omega
  have e6 : min (op + 1) op = op := by omega
  have e7 : a ≤ c := by omega
  have e8 : max c op = op := by omega
  have e9 : min op (b + 1) = b + 1 := by omega
  have e10 : min op (op + 1) = op := by omega
  have e11 : max c (b + 1) = c := by omega
  have hz (k : Nat) : (Ongeschiktheidsoorzaak.ander k != .zwangerschapVoorVerlof) = true := rfl
  have verbod : Ziekteverloop.ziektedagen { perioden := [{ van := a, totEnMet := some b, oorzaak := .ander m }, { van := c, oorzaak := .ander n }] } op = if c ≤ b + 28 then b + 1 - a + (op - c) else op - c := by
    by_cases k : c ≤ b + 1 + 27 <;>
      simp [Ziekteverloop.ziektedagen, Ziekteverloop.reeks, Ziekteverloop.stukken, Ziekteverloop.komendVerlof, Ziekteverloop.verlofperioden, Ziekteverloop.verlofVoorLoon, aaneengeslotenVerlof, Ziektestuk.knip, Ziektestuk.sluitAan, geteldeZiektedagen, langsteZiekteonderbreking, hz, e1, e2, e3, e4, e5, e6, h2, h3, k, List.filter]
  have loon : Ziekteverloop.dagenVoorLoon { perioden := [{ van := a, totEnMet := some b, oorzaak := .ander m }, { van := c, oorzaak := .ander n }] } op = if c ≤ b + 28 then b + 1 - a + (op - c) else op - c := by
    by_cases k : c ≤ b + 28
    · have k' : c < b + 1 + 28 := by omega
      simp [Ziekteverloop.dagenVoorLoon, Ziekteverloop.voorLoon, Ziekteverloop.oorzaakVoorLoon, Ziekteverloop.verlofVoorLoon, samengeteldePerioden, ziekteOpVolgorde, ziekteBuitenVerlof, aaneengeslotenVerlof, Ziekteperiode.invoegen, art7_629_lid10_samen, ziektedagenVoor,
        e1, e7, e8, e9, e10, e11, h3, k, k', List.filter]
    · have k' : ¬ c < b + 1 + 28 := by omega
      simp [Ziekteverloop.dagenVoorLoon, Ziekteverloop.voorLoon, Ziekteverloop.oorzaakVoorLoon, Ziekteverloop.verlofVoorLoon, samengeteldePerioden, ziekteOpVolgorde, ziekteBuitenVerlof, aaneengeslotenVerlof, Ziekteperiode.invoegen, art7_629_lid10_samen, ziektedagenVoor,
        e1, e7, e8, e10, h3, k, k', List.filter]
  exact ⟨verbod.trans loon.symm, verbod⟩

/-- **Ook rond het verlof tellen zij gelijk.** Zij was ziek van dag 1 tot en met `tot`, had verlof van dag 51 tot en met `eindeVerlof` en was weer ziek vanaf dag `weer`. Elk van deze gevallen geeft op dag 400 hetzelfde aantal dagen, met dezelfde of een andere oorzaak. -/
theorem art7_670_en_629_rondVerlof : ∀ tot ∈ [49, 50, 60], ∀ eindeVerlof ∈ [77, 78, 162], ∀ weer ∈ [150, 162, 163, 164], ∀ n ∈ [0, 1], let z : Ziekteverloop := { perioden := [{ van := 1, totEnMet := some tot }, { van := weer, oorzaak := .ander n }], verloven := [{ van := 51, bevallen := some 70, totEnMet := some eindeVerlof }] }
    z.ziektedagen 400 = z.dagenVoorLoon 400 := by decide +kernel

/-- **Ziek door de zwangerschap voor het verlof telt voor het loon wel mee, voor het opzegverbod niet.** Art. 7:629 lid 10 noemt "ziekte, zwangerschap of bevalling"; art. 7:670 lid 1 laat juist die dagen "niet in aanmerking". Wie dag 1 tot en met 50 zo ziek was, heeft na dertig dagen ziekte na het verlof voor het loon tachtig dagen gebruikt en voor het opzegverbod dertig, of zij nu één keer is ziekgemeld of voor en na het verlof apart. Komt de ziekte na het verlof door iets anders, dan telt ook het loon alleen die dertig. -/
theorem art7_670_en_629_zwangerschap : let z : Ziekteverloop := { perioden := [{ van := 1, oorzaak := .zwangerschapVoorVerlof }], verloven := [{ van := 51, bevallen := some 92, totEnMet := some 162 }] }
    let apart (o : Ongeschiktheidsoorzaak) := { z with perioden := [{ van := 1, totEnMet := some 50, oorzaak := .zwangerschapVoorVerlof }, { van := 163, oorzaak := o }] }
    z.ziektedagen 193 = 30 ∧ z.dagenVoorLoon 193 = 80 ∧ (apart (.zwangerschapNaVerlof 51)).ziektedagen 193 = 30 ∧ (apart (.zwangerschapNaVerlof 51)).dagenVoorLoon 193 = 80 ∧ (apart (.ander 0)).dagenVoorLoon 193 = 30 := by decide +kernel

/-- **Het loon stopt na 104 weken, het opzegverbod pas na twee jaren.** Wie op 1 januari 2024 ziek werd, heeft tot en met 28 december 2025 recht op loon en is tot en met 31 december beschermd tegen opzegging. -/
theorem art7_670_en_629_duur : let z := voorbeeldZiek ⟨2024, 1, 1⟩; let loon (op : Datum) := ({ voorbeeldverzuim with perioden := z.voorLoon op.nr } : Ziekteverzuim).binnenTijdvak op.nr; let verbod (op : Datum) := art7_670_lid1_verbod z op.nr none
    loon ⟨2025, 12, 28⟩ = true ∧ loon ⟨2025, 12, 29⟩ = false ∧ verbod ⟨2025, 12, 29⟩ = true ∧ verbod ⟨2025, 12, 31⟩ = true ∧ verbod ⟨2026, 1, 1⟩ = false := by decide +kernel

/-- **Komt dezelfde kwaal terug, dan eindigen loon en opzegverbod na de AOW-leeftijd meestal op dezelfde dag; bij een nieuwe kwaal of aan het eind van de twee jaren niet.** Hij was dertig dagen ziek, werd op dag 40 AOW'er en is vanaf dag 45 weer ziek. Hij is tot en met dag 86 beschermd, want de ongeschiktheid begon voor die
leeftijd. Het loon loopt bij dezelfde kwaal ook tot en met dag 86, maar bij een nieuwe maar tot en met dag 56. De bescherming is dezelfde als hij pas op dag 45 AOW'er wordt.
Wie op 1 januari 2024 ziek werd en op 1 december 2025 AOW'er, loopt tegen het maximum aan: het loon stopt na 104 weken, op 28 december, en het verbod na twee jaren, op 31 december. -/
theorem art7_670_en_629_aow : let z (n : Nat) : Ziekteverloop := { perioden := [{ van := 1, totEnMet := some 30 }, { van := 45, oorzaak := .ander n }], aow := some 40 }
    let beide (n : Nat) (op : Dag) := (({ voorbeeldverzuim with perioden := (z n).voorLoon op, aowOp := some 40 } : Ziekteverzuim).binnenTijdvak op, art7_670_lid1_verbod (z n) op none)
    beide 0 86 = (true, true) ∧ beide 0 87 = (false, false) ∧ beide 1 56 = (true, true) ∧ beide 1 57 = (false, true) ∧ beide 1 86 = (false, true) ∧ beide 1 87 = (false, false) ∧ art7_670_lid1_verbod { z 1 with aow := some 45 } 86 none = true ∧ art7_670_lid1_verbod { z 1 with aow := some 45 } 87 none = false ∧
    (let lang := { voorbeeldZiek ⟨2024, 1, 1⟩ with aow := some (Datum.nr ⟨2025, 12, 1⟩) }; let loon (op : Datum) := ({ voorbeeldverzuim with perioden := lang.voorLoon op.nr, aowOp := lang.aow } : Ziekteverzuim).binnenTijdvak op.nr; let verbod (op : Datum) := art7_670_lid1_verbod lang op.nr none
      loon ⟨2025, 12, 28⟩ = true ∧ loon ⟨2025, 12, 29⟩ = false ∧ verbod ⟨2025, 12, 29⟩ = true ∧ verbod ⟨2025, 12, 31⟩ = true ∧ verbod ⟨2026, 1, 1⟩ = false) := by decide +kernel

/-- **Wie al voor zijn AOW-leeftijd ziek was, houdt daarna zes weken, ook als de oorzaak intussen een andere is.** Hij was ziek van dag 1 tot en met 50 en werd op dag 40 AOW'er. Kreeg hij op dag 51 een andere kwaal, dan is hij tot en met dag 81 beschermd; was hij eerst een dag beter, dan tot en met dag 82. Na 27 dagen beter
is het tot en met dag 108: de dagen 40 tot en met 50 tellen mee. Na 28 dagen beter begint er een nieuwe ongeschiktheid met een eigen zes weken, tot en met dag 120. -/
theorem art7_670_lid1_aowAndereOorzaak : let v (weer op : Dag) := art7_670_lid1_verbod { perioden := [{ van := 1, totEnMet := some 50 }, { van := weer, oorzaak := .ander 1 }], aow := some 40 } op none
    v 51 81 = true ∧ v 51 82 = false ∧ v 52 82 = true ∧ v 52 83 = false ∧ v 78 108 = true ∧ v 78 109 = false ∧ v 79 120 = true ∧ v 79 121 = false := by decide +kernel

/-- **Delen van het verlof die direct op elkaar aansluiten, zijn samen één verlof.** Zij was ziek tot en met dag 50, had verlof van dag 51 tot en met 162 en een later deel van dag 163 tot en met 170, en was vanaf dag 171 weer ziek door dezelfde oorzaak: de vijftig dagen tellen mee. Zit er een dag tussen de delen, dan niet. -/
theorem art7_670_lid1_aansluitendVerlof : let z (later : Dag) : Ziekteverloop := { perioden := [{ van := 1, totEnMet := some 50 }, { van := 171 }], verloven := [{ van := 51, bevallen := some 92, totEnMet := some 162, later := [(later, 170)] }] }
    (z 163).ziektedagen 181 = 60 ∧ (z 163).dagenVoorLoon 181 = 60 ∧ (z 164).ziektedagen 181 = 10 ∧ (z 164).dagenVoorLoon 181 = 10 := by decide +kernel

/-- **Een laat opgenomen deel van het eerste verlof maakt van een tweede zwangerschap geen eerste.** Het eerste verlof liep van dag 51 tot en met 162 en van dag 220 tot en met 230, het tweede begint op dag 450. Was zij van dag 200 tot en met 300 ziek door de tweede zwangerschap, dan telt daarvan geen dag mee. Loopt die ziekte
door tot na het tweede verlof, dan telt zij vanaf dan, ook als zij begon op de eerste dag van dat verlof. -/
theorem art7_670_lid1_tweedeZwangerschap : let z (tot : Dag) : Ziekteverloop := { perioden := [{ van := 200, totEnMet := some tot, oorzaak := .zwangerschapVoorVerlof }], verloven := [{ van := 51, bevallen := some 92, totEnMet := some 162, later := [(220, 230)] }, { van := 450, bevallen := some 491, totEnMet := some 561 }] }
    (z 300).ziektedagen 290 = 0 ∧ (z 900).ziektedagen 440 = 0 ∧ (z 900).ziektedagen 572 = 10 ∧ ((z 900).reeks 572).map (·.oorzaak) = [.zwangerschapNaVerlof 450] ∧
    { z 900 with perioden := [{ van := 450, oorzaak := .zwangerschapVoorVerlof }] }.ziektedagen 572 = 10 := by decide +kernel

/-- **Wordt zij pas tijdens het verlof ziek door de zwangerschap of de bevalling, dan telt de tijd na het verlof net zo goed.** Het verlof loopt van dag 450 tot en met 561, met de bevalling op dag 491. Ziekte tot en met die dag wordt ingevoerd als `zwangerschapVoorVerlof`, ziekte die erna begint als `zwangerschapNaVerlof`. Na tien dagen ziekte na het
verlof zijn er tien geteld, ook voor het loon, behalve dat daar dag 449 meetelt. -/
theorem art7_670_lid1_ziekInVerlof : let z (van : Dag) (o : Ongeschiktheidsoorzaak) : Ziekteverloop := { perioden := [{ van := van, oorzaak := o }], verloven := [{ van := 450, bevallen := some 491, totEnMet := some 561 }] }; let t (z : Ziekteverloop) := (z.ziektedagen 572, z.dagenVoorLoon 572)
    [449, 450, 451, 491].map (fun van => t (z van .zwangerschapVoorVerlof)) = [(10, 11), (10, 10), (10, 10), (10, 10)] ∧ [492, 500, 561].map (fun van => t (z van (.zwangerschapNaVerlof 450))) = [(10, 10), (10, 10), (10, 10)] ∧
    [451, 491, 492].map (z 0 (.ander 0)).komendVerlof = [some 450, some 450, none] ∧ [499, 561, 562].map ({ verloven := [{ van := 450, totEnMet := some 561 }] } : Ziekteverloop).komendVerlof = [some 450, some 450, none] ∧
    ({ verloven := [{ van := 450 }] } : Ziekteverloop).komendVerlof 500 = some 450 := by decide +kernel

/-- **Wie na de bevalling opnieuw zwanger is en daar ziek van wordt, is ziek van de tweede zwangerschap, ook als het eerste verlof nog loopt.** Het eerste verlof liep van dag 51 tot en met 162, met de bevalling op dag 92; het tweede van dag 370 tot en met 481. Was zij ziek vanaf dag 155, dan telt daarvan voor het opzegverbod niets tot na
het tweede verlof. Voor het loon tellen de 207 dagen tussen de twee verloven wel, en de ziekte na het tweede verlof hoort erbij. -/
theorem art7_670_lid1_zwangerInVerlof : let z (tot : Option Dag) : Ziekteverloop := { perioden := [{ van := 155, totEnMet := tot, oorzaak := .zwangerschapVoorVerlof }], verloven := [{ van := 51, bevallen := some 92, totEnMet := some 162 }, { van := 370, bevallen := some 411, totEnMet := some 481 }] }
    let weer := { z none with perioden := [{ van := 155, totEnMet := some 369, oorzaak := .zwangerschapVoorVerlof }, { van := 482, oorzaak := .zwangerschapNaVerlof 370 }] }
    (z (some 300)).ziektedagen 290 = 0 ∧ (z none).ziektedagen 492 = 10 ∧ (z none).dagenVoorLoon 492 = 217 ∧ weer.ziektedagen 492 = 10 ∧ weer.dagenVoorLoon 492 = 217 := by decide +kernel

/-! ## Langer dan twee jaren (art. 7:670 lid 11) -/

/-- **Tien dagen te laat met de WIA-aanvraag is tien dagen langer bescherming**, en een straf van het UWV van een jaar komt daar nog bij. Is de aanvraag nog niet gedaan, dan loopt de vertraging op. Een vroege aanvraag verkort niets, en wat na de peildag gebeurt, telt nog niet. -/
theorem art7_670_lid11_verlenging : let ziek := voorbeeldZiek ⟨2024, 1, 1⟩; let begin_ := Datum.nr ⟨2024, 1, 1⟩; let uiterlijk := Datum.nr ⟨2025, 10, 12⟩
    let v (gedaan : Option Dag) (straf : Nat) (op : Datum) := art7_670_lid1_verbod { ziek with verlengingen := [{ eersteDag := begin_, wiaTekortWerkgever := straf }], aanvragen := [{ eersteDag := begin_, uiterlijk := uiterlijk, gedaan := gedaan }] } op.nr none
    v (some (uiterlijk + 10)) 0 ⟨2026, 1, 10⟩ = true ∧ v (some (uiterlijk + 10)) 0 ⟨2026, 1, 11⟩ = false ∧ v (some (uiterlijk + 10)) 364 ⟨2027, 1, 9⟩ = true ∧ v (some (uiterlijk + 10)) 364 ⟨2027, 1, 10⟩ = false ∧
    v none 0 ⟨2026, 6, 1⟩ = true ∧ v (some (uiterlijk - 30)) 0 ⟨2025, 12, 31⟩ = true ∧ v (some (uiterlijk - 30)) 0 ⟨2026, 1, 1⟩ = false ∧
    ((WiaAanvraagverloop.mk 1 100 (some 110)).verlenging 105).dagen = 5 ∧ ((WiaAanvraagverloop.mk 1 100 (some 110)).verlenging 200).dagen = 10 ∧ ((WiaAanvraagverloop.mk 1 100 none).verlenging 200).dagen = 100 := by decide +kernel

/-- **De verlenging schuift de twee jaren op, maar niet de zes weken na de AOW-leeftijd.** Wie in het verlengde deel die leeftijd bereikt, is al langer dan twee jaren beschermd geweest en verliest de bescherming meteen. -/
theorem art7_670_lid11_opzeggen : let z (aow : Option Dag) : Ziekteverloop := { voorbeeldZiek ⟨2024, 1, 1⟩ with verlengingen := [{ eersteDag := Datum.nr ⟨2024, 1, 1⟩, wiaTekortWerkgever := 364 }], aow := aow }
    let v (z : Ziekteverloop) (op : Datum) := art7_670_lid1_verbod z op.nr none
    v (z none) ⟨2026, 12, 30⟩ = true ∧ v (z none) ⟨2026, 12, 31⟩ = false ∧ v (z (some (Datum.nr ⟨2026, 3, 1⟩))) ⟨2026, 2, 28⟩ = true ∧ v (z (some (Datum.nr ⟨2026, 3, 1⟩))) ⟨2026, 3, 1⟩ = false ∧
    v (z (some (Datum.nr ⟨2023, 3, 1⟩))) ⟨2024, 2, 11⟩ = true ∧ v (z (some (Datum.nr ⟨2023, 3, 1⟩))) ⟨2024, 2, 12⟩ = false := by decide +kernel

/-- **Een verlenging geldt alleen voor de ziekte waarbij zij is vastgesteld.** Was hij daarna een half jaar beter en wordt hij dan weer ziek, dan heeft hij gewoon twee jaren. Valt de opgegeven eerste dag net voor de ziekte, dan telt de eerste ziektedag erna. -/
theorem art7_670_lid11_eenTijdvak : let z (eerste : Datum) : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2022, 1, 1⟩, totEnMet := some (Datum.nr ⟨2023, 6, 30⟩) }, { van := Datum.nr ⟨2024, 1, 1⟩ }], verlengingen := [{ eersteDag := eerste.nr, wiaTekortWerkgever := 364 }] }
    let v (eerste op : Datum) := art7_670_lid1_verbod (z eerste) op.nr none
    v ⟨2022, 1, 1⟩ ⟨2025, 12, 31⟩ = true ∧ v ⟨2022, 1, 1⟩ ⟨2026, 1, 1⟩ = false ∧ v ⟨2024, 1, 1⟩ ⟨2026, 1, 1⟩ = true ∧ v ⟨2023, 12, 20⟩ ⟨2026, 12, 30⟩ = true ∧ v ⟨2023, 12, 20⟩ ⟨2026, 12, 31⟩ = false ∧
    (z ⟨2023, 6, 30⟩).verlengd (Datum.nr ⟨2024, 6, 1⟩) = 0 ∧ (z ⟨2023, 6, 30⟩).verlengd (Datum.nr ⟨2023, 6, 30⟩) = 364 ∧ (z ⟨2024, 1, 1⟩).verlengd (Datum.nr ⟨2023, 6, 1⟩) = 0 := by decide +kernel

/-! ## Niet meewerken aan herstel (art. 7:670a lid 1) -/

/-- Een zieke werknemer die iets weigert wat de werkgever van hem vraagt. -/
@[artikel "7:670a" 1]
structure Herstelweigering where
  /-- `aowLeeftijd` hoeft niet te worden ingevuld voor het opzegverbod: dat volgt uit `Ziekteverloop.aow`. -/
  geval : Ziektegeval
  vraag : Herstelvraag
  deugdelijkeGrond : Bool := false
  /-- De werkgever heeft hem "schriftelijk … gemaand tot nakoming". -/
  schriftelijkGemaand : Bool := false
  /-- De werkgever heeft "om die reden" de betaling van het loon gestaakt. -/
  loonGestaakt : Bool := false
  /-- Hij gaf daarvan onverwijld kennis, zoals art. 7:629 lid 7 vraagt. -/
  loonstopGemeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:670a lid 1: vervalt het opzegverbod bij ziekte? De werknemer weigert "zonder deugdelijke grond" een plicht uit art. 7:660a, en de werkgever heeft hem schriftelijk gemaand of het loon gestaakt. -/
@[artikel "7:670a" 1]
def art7_670a_lid1_vervalt (w : Herstelweigering) : Bool :=
  art7_660a_verplicht w.geval w.vraag && !w.deugdelijkeGrond && (w.schriftelijkGemaand || (w.loonGestaakt && w.loonstopGemeld))

/-- De weigering, met de AOW-leeftijd zoals die uit het ziekteverloop en dag `op` volgt. -/
@[artikel "7:670a" 1]
def Herstelweigering.opDag (w : Herstelweigering) (z : Ziekteverloop) (op : Dag) : Herstelweigering := { w with geval := { w.geval with aowLeeftijd := z.aow.any (· ≤ op) } }

/-- Gaat deze grond van art. 7:629 lid 3 over de plicht die hij weigert? Passende arbeid bij onderdeel c, voorschriften en maatregelen bij d, het plan van aanpak bij e. Ook onderdeel b telt als hij juist door deze weigering zijn genezing belemmert (`belemmertGenezing`), zoals bij een voorschrift dat zijn genezing dient. -/
@[artikel "7:670a" 1, artikel "7:629" 3, artikel "7:660a" 1]
def Herstelvraag.zelfdePlicht (belemmertGenezing : Bool) : Herstelvraag → Loonverliesgrond → Bool
  | .arbeid .., .passendeArbeid .. | .voorschrift .., .voorschriften .. | .maatregel .., .voorschriften .. | .planVanAanpak _, .planVanAanpak _ => true
  | _, .genezing _ => belemmertGenezing
  | _, _ => false

/-- De weigering nadat de werkgever het loon stopte op grond `l` van art. 7:629 lid 3. Dat telt alleen als hij het "om die reden" deed: om de plicht die de werknemer weigert, en op een grond die zich echt voordoet. Of hij de loonstop op tijd meldde, staat bij die loonstop (lid 7). `geenPlan`: zie `Ziekteverzuim.geenPlan`; `belemmertGenezing`: door deze weigering belemmert of vertraagt hij zijn genezing. -/
@[artikel "7:670a" 1, artikel "7:629" 3, artikel "7:629" 7]
def Herstelweigering.naLoonstop (w : Herstelweigering) (l : Loonverlies) (geenPlan : Bool) (belemmertGenezing : Bool := false) : Herstelweigering :=
  { w with loonGestaakt := w.vraag.zelfdePlicht belemmertGenezing l.grond && l.grond.vervuld geenPlan, loonstopGemeld := l.onverwijldGemeld }

/-- Art. 7:670 lid 1 met 7:670a lid 1: het opzegverbod bij ziekte, als de werknemer misschien iets weigert. -/
@[artikel "7:670" 1, artikel "7:670a" 1]
def opzegverbodBijZiekte (z : Ziekteverloop) (op : Dag) (verzoekOntvangen : Option Dag) (weigering : Option Herstelweigering) : Bool :=
  art7_670_lid1_verbod z op verzoekOntvangen && !weigering.any fun w => art7_670a_lid1_vervalt (w.opDag z op)

/-- **Wie passend werk weigert, verliest zijn ontslagbescherming pas na een schriftelijke waarschuwing of een gemelde loonstop.** Met een goede reden mag hij weigeren, en een plicht die hij niet heeft, kan hij niet schenden. -/
theorem art7_670a_lid1_gevallen : let w : Herstelweigering := { geval := { ziekVoorEigenWerk := true }, vraag := .arbeid true false true }
    let v (w : Herstelweigering) := opzegverbodBijZiekte (voorbeeldZiek ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 6, 1⟩) none (some w)
    opzegverbodBijZiekte (voorbeeldZiek ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 6, 1⟩) none none = true ∧ v w = true ∧ v { w with schriftelijkGemaand := true } = false ∧ v { w with loonGestaakt := true } = false ∧ v { w with loonGestaakt := true, loonstopGemeld := false } = true ∧
    v { w with schriftelijkGemaand := true, deugdelijkeGrond := true } = true ∧ v { w with schriftelijkGemaand := true, vraag := .arbeid false false true } = true ∧
    v { w with schriftelijkGemaand := true, vraag := .planVanAanpak .evalueren } = false := by decide +kernel

/-- **Een loonstop wegens geweigerd passend werk kost de ontslagbescherming precies als hij ook het loon kost.** Meldde de werkgever hem te laat, dan moet hij het loon doorbetalen (art. 7:629 lid 7) en blijft ook het opzegverbod. Was het werk niet passend of had de werknemer een goede reden, dan gebeurt geen van beide. -/
theorem art7_670a_lid1_en_629_lid7 (d : Dag) (berekend nietTeVergen gelegenheid reden gemeld geenPlan : Bool) : let l : Loonverlies := { grond := .passendeArbeid true berekend nietTeVergen gelegenheid reden, van := d, onverwijldGemeld := gemeld }
    let w : Herstelweigering := { geval := { ziekVoorEigenWerk := true }, vraag := .arbeid berekend nietTeVergen gelegenheid, deugdelijkeGrond := reden }
    art7_670a_lid1_vervalt (w.naLoonstop l geenPlan) = l.treft geenPlan d := by
  cases berekend <;> cases nietTeVergen <;> cases gelegenheid <;> cases reden <;> cases gemeld <;>
    simp [Herstelweigering.naLoonstop, Herstelvraag.zelfdePlicht, art7_670a_lid1_vervalt, art7_660a_verplicht, art7_658a_lid4_passend, Loonverlies.treft, Loonverliesgrond.vervuld, Loonverliesgrond.geheel]

/-- **Een loonstop om iets anders haalt het opzegverbod niet weg.** Hij weigert passend werk, maar het loon stopte omdat hij zijn genezing tegenwerkte, omdat hij het plan van aanpak weigerde, of wegens werk dat hem niet was aangeboden: dan is het loon niet "om die reden" gestaakt. Bij een voorschrift of een plan van aanpak gaat het
om de grond die daarbij hoort. -/
theorem art7_670a_lid1_omDieReden : let w (q : Herstelvraag) : Herstelweigering := { geval := { ziekVoorEigenWerk := true }, vraag := q }; let v (q : Herstelvraag) (grond : Loonverliesgrond) := art7_670a_lid1_vervalt ((w q).naLoonstop { grond := grond } false)
    let werk := Herstelvraag.arbeid true false true; let passend := Loonverliesgrond.passendeArbeid true true false true false
    v werk passend = true ∧ v werk (.genezing true) = false ∧ v werk (.planVanAanpak false) = false ∧ v werk (.voorschriften true true false) = false ∧ v werk (.passendeArbeid true true false false false) = false ∧ v werk .opzet = false ∧
    v (.voorschrift .werkgever true) (.voorschriften true true false) = true ∧ v (.maatregel .werkgever true) (.voorschriften true true false) = true ∧ v (.maatregel .werkgever true) passend = false ∧
    v (.planVanAanpak .evalueren) (.planVanAanpak false) = true ∧ v (.planVanAanpak .evalueren) passend = false := by decide

/-- **Wie niet rust zoals de bedrijfsarts redelijk voorschrijft en zo zijn genezing vertraagt, verliest zijn ontslagbescherming als de werkgever daarom het loon stopt** (art. 7:629 lid 3 onder b). Belemmert hij zijn genezing op een andere manier, dan stopte het loon niet om de geweigerde plicht. Een onredelijk voorschrift mag hij weigeren, en een
te late melding telt niet. -/
theorem art7_670a_lid1_genezing : let v (redelijk belemmert toedoen gemeld : Bool) := art7_670a_lid1_vervalt (Herstelweigering.naLoonstop { geval := { ziekVoorEigenWerk := true }, vraag := .voorschrift .aangewezenDeskundige redelijk } { grond := .genezing toedoen, onverwijldGemeld := gemeld } false belemmert)
    v true true true true = true ∧ v true false true true = false ∧ v false true true true = false ∧ v true true false true = false ∧ v true true true false = false := by decide

/-- **Na de AOW-leeftijd hoeft hij niet aan een plan van aanpak mee te werken, en kost weigeren hem dus geen bescherming.** Beslissend is of hij die leeftijd op de dag van opzegging heeft; wat bij de weigering is ingevuld, doet er niet toe. -/
theorem art7_670a_lid1_aow (ingevuld : Bool) : let w : Herstelweigering := { geval := { ziekVoorEigenWerk := true, aowLeeftijd := ingevuld }, vraag := .planVanAanpak .evalueren, schriftelijkGemaand := true }; let op := Datum.nr ⟨2026, 6, 1⟩
    let v (aow : Option Dag) := opzegverbodBijZiekte { voorbeeldZiek ⟨2026, 5, 1⟩ with aow := aow } op none (some w)
    v none = false ∧ v (some op) = true ∧ v (some (op + 1)) = false := by cases ingevuld <;> decide +kernel

/-- **Naar de letter beloont de wet de weigeraar.** Lid 1 zet "artikel 670, lid 1, onderdeel a" buiten toepassing. Dat onderdeel is de uitzondering die het verbod na twee jaren laat eindigen. Zonder die uitzondering blijft van lid 1 over: niet opzeggen zolang hij ziek is, tenzij hij ziek werd na de aanvraag. Dan zou iemand die al drie jaar ziek is en weigert mee te werken, beschermd zijn, en iemand die wel meewerkt niet. Bedoeld is dat het verbod zelf vervalt. -/
@[verkeerdeVerwijzing in "7:670a" lid 1, staat "7:670" lid 1 onder "a", bedoeld "7:670" lid 1]
theorem art7_670a_lid1_verkeerdOnderdeel : let z := voorbeeldZiek ⟨2023, 6, 1⟩; let op := Datum.nr ⟨2026, 6, 1⟩
    let w : Herstelweigering := { geval := { ziekVoorEigenWerk := true }, vraag := .arbeid true false true, schriftelijkGemaand := true }
    let zonderOnderdeelA := (z.aanvang op).isSome && !z.begonnenNa op none
    art7_670a_lid1_vervalt w = true ∧ zonderOnderdeelA = true ∧ opzegverbodBijZiekte z op none none = false ∧ opzegverbodBijZiekte z op none (some w) = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
