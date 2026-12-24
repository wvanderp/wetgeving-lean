import Wetgeving.Rijk.Gemeentewet.H15.Heffing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Gemeentewet, hoofdstuk XV: naheffing van parkeerbelasting en de wielklem (art. 234 en 235)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

Tijdstippen bij de wielklem zijn in hele uren (`Uur`), termijnen van dagen en langer in dagen. Bedragen zijn in centen.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 234: voldoen en naheffen -/

/-- Art. 234 lid 1: parkeerbelasting (art. 225 lid 1 onder a) wordt geheven door voldoening op aangifte of op andere wijze, dus niet bij
aanslag. -/
@[artikel "234" 1]
def art234_lid1_wijze (w : Heffingswijze) : Bool := w == .voldoeningOpAangifte || w == .andere

/-- Hoe iemand zegt te hebben voldaan (art. 234 lid 2). -/
@[artikel "234" 2]
inductive Parkeervoldoening where
  /-- Onder a: de meter of automaat, bij de aanvang van het parkeren en volgens de voorschriften. -/
  | meterOfAutomaat (bijAanvang volgensVoorschrift : Bool)
  /-- Onder b: na een wielklem, op de door het college bepaalde wijze. -/
  | naWielklem (volgensCollege : Bool)
  | anders
  deriving DecidableEq, Repr

/-- Art. 234 lid 2: "uitsluitend" deze twee gelden als voldoening op aangifte. Een kaartje dat pas later is gekocht telt dus niet. -/
@[artikel "234" 2]
def Parkeervoldoening.geldt : Parkeervoldoening → Bool
  | .meterOfAutomaat b v => b && v
  | .naWielklem v => v
  | .anders => false

/-- Art. 234 lid 3: de uren waarover wordt nageheven: één, tenzij aannemelijk is dat het voertuig langer onbetaald stond (`aannemelijk`:
hoeveel minuten). Interpretatiekeuze: dan de werkelijke duur, naar boven afgerond op hele uren; de wet zegt alleen dat het ene uur wijkt. -/
@[artikel "234" 3]
def art234_lid3_uren (aannemelijk : Nat) : Nat := if aannemelijk ≤ 60 then 1 else (aannemelijk + 59) / 60

/-- Wie vijf minuten onbetaald stond, betaalt toch een heel uur: het is een minimum, geen vermoeden dat kan worden weerlegd. -/
theorem art234_minstensEenUur (m : Nat) : 1 ≤ art234_lid3_uren m := by unfold art234_lid3_uren; split <;> omega

/-- Art. 234 lid 4: artikelen over boetes uit de Algemene wet inzake rijksbelastingen die bij parkeerbelasting niet gelden. -/
@[artikel "234" 4]
def art234_lid4_buitenToepassing : List String := ["67b", "67c", "67f"]

vereist AlgemeneWetInzakeRijksbelastingen art "67c" voor art234_lid4_buitenToepassing omdat "bij parkeerbelasting geen boete, maar kosten (lid 5)"

/-- Naheffingsaanslagen voor één voertuig in één aaneengesloten periode: de kalenderdag van elke aanslag en de uren. -/
@[artikel "234" 5]
structure Naheffingsreeks where
  aanslagen : List (Dag × Nat)
  /-- Het uurtarief en de kosten per aanslag (lid 6: uit de verordening). -/
  uurtarief : Nat
  kosten : Nat
  /-- Lid 6: het maximum uit de algemene maatregel van bestuur. -/
  maximum : Nat
  deriving DecidableEq, Repr

namespace Naheffingsreeks

/-- Art. 234 lid 5: hoe vaak kosten in rekening komen: eenmaal per kalenderdag. -/
@[artikel "234" 5]
def aantalKosten (r : Naheffingsreeks) : Nat := (r.aanslagen.map (·.1)).eraseDups.length

/-- Art. 234 lid 3, 5 en 6: het totaal. De belasting komt er elke keer bij, de kosten niet. -/
@[artikel "234" 3, artikel "234" 5, artikel "234" 6]
def totaal (r : Naheffingsreeks) : Nat := (r.aanslagen.map (·.2 * r.uurtarief)).sum + r.aantalKosten * min r.kosten r.maximum

end Naheffingsreeks

/-- Twee naheffingen op één dag: eenmaal kosten. Over middernacht heen: tweemaal, ook als er maar een uur tussen zit. -/
theorem naheffing_perKalenderdag :
    (Naheffingsreeks.mk [(100, 1), (100, 1)] 300 7000 7690).totaal = 7600 ∧
      (Naheffingsreeks.mk [(100, 1), (101, 1)] 300 7000 7690).totaal = 14600 := by decide

/-- Een gemeente die meer kosten vraagt dan het maximum, krijgt het maximum. -/
example : (Naheffingsreeks.mk [(100, 1)] 0 9000 7690).totaal = 7690 := by decide

/-- Het aanslagbiljet (art. 234 lid 7). -/
@[artikel "234" 7]
inductive Parkeerbiljet where
  | toegezondenOfUitgereikt
  /-- Op of aan het voertuig; `kenteken`: `none` als het er geen heeft. -/
  | aanVoertuig (kenteken : Option String)
  deriving DecidableEq, Repr

/-- Art. 234 lid 7: wat het biljet vermeldt om te weten voor wie het is. Aan het voertuig nooit de naam. -/
@[artikel "234" 7]
def Parkeerbiljet.vermeldt (naam kenmerken : String) : Parkeerbiljet → String
  | .toegezondenOfUitgereikt => naam
  | .aanVoertuig k => k.getD kenmerken

vereist Invorderingswet1990 art "8" lid 1 voor Parkeerbiljet omdat "gewone bekendmaking van het aanslagbiljet"

/-- Art. 234 lid 8: de naheffing is direct en ineens invorderbaar; de zes weken van de Invorderingswet gelden niet. -/
@[artikel "234" 8]
def art234_lid8_invorderbaar (opgelegd : Dag) : Dag := opgelegd

/-! ## Art. 235: de wielklem -/

/-- Een tijdstip in hele uren. -/
@[artikel "235" 5]
abbrev Uur := Nat

/-- Wat de belastingverordening over de wielklem bepaalt. -/
@[artikel "235" 1, artikel "235" 2, artikel "235" 5]
structure Wielklemregeling where
  /-- Lid 1: de verordening kent de wielklem. -/
  toegestaan : Bool
  /-- Lid 5: na hoeveel uur mag worden weggesleept. -/
  urenTotWegslepen : Nat
  deriving DecidableEq, Repr

/-- Art. 235 lid 5: ten minste 24 uur. -/
@[artikel "235" 5]
def Wielklemregeling.geldig (r : Wielklemregeling) : Bool := decide (24 ≤ r.urenTotWegslepen)

/-- Art. 235 lid 1 en 2: mag de klem erop? Pas direct na het uitreiken of aanbrengen van het biljet, en alleen op een aangewezen plaats. Bij
toezending per post kan het dus niet. -/
@[artikel "235" 1, artikel "235" 2]
def Wielklemregeling.magAanbrengen (r : Wielklemregeling) (biljetUitgereiktOfAanVoertuig aangewezenPlaats : Bool) : Bool :=
  r.toegestaan && biljetUitgereiktOfAanVoertuig && aangewezenPlaats

/-- Art. 235 lid 5: mag het voertuig op dit tijdstip worden weggesleept? -/
@[artikel "235" 5]
def Wielklemregeling.magWegslepen (r : Wielklemregeling) (aangebracht nu : Uur) : Bool :=
  r.toegestaan && decide (aangebracht + r.urenTotWegslepen ≤ nu)

/-- Onder een geldige verordening heeft de eigenaar altijd minstens een etmaal om te betalen voordat de auto weggaat. -/
theorem Wielklemregeling.etmaal (r : Wielklemregeling) (a nu : Nat) (hg : r.geldig = true) (h : r.magWegslepen a nu = true) :
    a + 24 ≤ nu := by
  simp only [geldig, magWegslepen, Bool.and_eq_true, decide_eq_true_eq] at hg h
  exact Nat.le_trans (Nat.add_le_add_left hg a) h.2

/-- De bedragen die openstaan (art. 235 lid 3, 5, 8 en 10). -/
@[artikel "235" 3, artikel "235" 4, artikel "235" 8, artikel "235" 10]
structure Klemschuld where
  naheffing : Nat
  /-- Aanbrengen en verwijderen van de klem. -/
  kostenKlem : Nat
  /-- Overbrengen en bewaren, met de kosten van opsporing en kennisgeving (lid 10) en van de verkoop (lid 11, slot). -/
  kostenBewaring : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 235 lid 4 en 8: alles moet zijn betaald voordat de klem eraf gaat of het voertuig wordt teruggegeven. -/
@[artikel "235" 4, artikel "235" 8]
def Klemschuld.teBetalen (k : Klemschuld) : Nat := k.naheffing + k.kostenKlem + k.kostenBewaring

@[inherit_doc Klemschuld.teBetalen, artikel "235" 4, artikel "235" 8]
def Klemschuld.vrij (k : Klemschuld) (betaald : Nat) : Bool := decide (k.teBetalen ≤ betaald)

/-- Wie bericht krijgt van de bewaring (art. 235 lid 9). -/
@[artikel "235" 9]
inductive Kennisgevingsgeval where
  /-- Onder a: een motorrijtuig met een kenteken. -/
  | kentekenhouder
  /-- Onder b: wie aangifte van vermissing deed. -/
  | aangeverVermissing
  /-- Onder c: door de minister bepaalde gevallen. -/
  | ministerieleRegeling
  deriving DecidableEq, Repr

vereist Wegenverkeerswet1994 art "36" lid 1 voor Kennisgevingsgeval omdat "onder a: het kenteken"

/-- Art. 235 lid 9: aan wie het bericht gaat. Interpretatiekeuze: bij een gestolen auto met kenteken krijgen beiden bericht; de onderdelen
sluiten elkaar niet uit. -/
@[artikel "235" 9]
def art235_lid9_ontvangers (kenteken vermissing inRegeling : Bool) : List Kennisgevingsgeval :=
  (if kenteken then [.kentekenhouder] else []) ++ (if vermissing then [.aangeverVermissing] else []) ++
    (if inRegeling then [.ministerieleRegeling] else [])

/-- Art. 235 lid 9: moet er na dit aantal uren bericht uitgaan? Als het voertuig binnen 48 uur niet is afgehaald. -/
@[artikel "235" 9]
def art235_lid9_kennisgevingNodig (urenInBewaring : Nat) (afgehaald : Bool) : Bool := !afgehaald && decide (48 ≤ urenInBewaring)

/-- Art. 235 lid 9: de laatste dag voor dat bericht: "zo mogelijk binnen zeven dagen". Interpretatiekeuze: te rekenen vanaf het einde van de
48 uur (`na48Uur`); de tekst kan ook op het begin van de bewaring slaan. Het is een streeftermijn. -/
@[artikel "235" 9]
def art235_lid9_uiterlijk (na48Uur : Dag) : Option Dag := AlgemeneTermijnenwet.einddag na48Uur (.dagen 7)

/-- Een voertuig in bewaring (art. 235 lid 11). -/
@[artikel "235" 11]
structure Voertuigbewaring where
  begin_ : Dag
  /-- Lid 9: de dag waarop het bericht uitging, als dat mogelijk was. -/
  kennisgeving : Option Dag := none
  /-- Lid 11, tweede volzin: de schuld met de geraamde verkoopkosten wordt onevenredig hoog tegenover de waarde. -/
  onevenredig : Bool := false
  deriving DecidableEq, Repr

/-- Art. 235 lid 11: mag het voertuig op deze dag worden verkocht, weggegeven of vernietigd? Na drie maanden, of eerder als de kosten
onevenredig worden, maar nooit binnen twee weken na het bericht. Interpretatiekeuze: kon geen bericht worden gestuurd ("zo mogelijk"), dan
gelden die twee weken niet; in de andere lezing blokkeert een ontbrekend bericht de verkoop. -/
@[artikel "235" 11]
def Voertuigbewaring.magVerkopen (b : Voertuigbewaring) (dag : Dag) : Bool :=
  (decide (Kalender.maandenLater b.begin_ 3 < dag) || b.onevenredig) && b.kennisgeving.all (fun k => decide (k + weken 2 < dag))

/-- Ook als bewaren onevenredig duur is, blijven de twee weken na het bericht staan. -/
theorem Voertuigbewaring.tweeWeken (b : Voertuigbewaring) (k dag : Dag) (h : b.kennisgeving = some k) (hd : dag ≤ k + weken 2) :
    b.magVerkopen dag = false := by
  simp only [magVerkopen, h, Option.all_some, Bool.and_eq_false_iff]
  exact Or.inr (decide_eq_false (Nat.not_lt_of_le hd))

/-- Art. 235 lid 11: wat er met het voertuig gebeurt: verkopen, en alleen als dat niet kan weggeven of vernietigen. -/
@[artikel "235" 11]
def art235_lid11_magWeggevenOfVernietigen (verkoopMogelijk : Bool) : Bool := !verkoopMogelijk

/-- De verdeling van de verkoopopbrengst (art. 235 lid 12). -/
@[artikel "235" 12]
structure Opbrengstverdeling where
  kosten : Nat
  naheffing : Nat
  /-- Het batig saldo: drie jaar voor de oude eigenaar, daarna voor de gemeente. -/
  saldo : Nat
  deriving DecidableEq, Repr

/-- Art. 235 lid 12: eerst de kosten, dan de naheffing, en de rest is saldo. -/
@[artikel "235" 12]
def Klemschuld.verdeel (k : Klemschuld) (opbrengst : Nat) : Opbrengstverdeling :=
  let kosten := min opbrengst (k.kostenKlem + k.kostenBewaring)
  let naheffing := min (opbrengst - kosten) k.naheffing
  ⟨kosten, naheffing, opbrengst - kosten - naheffing⟩

/-- De verdeling is sluitend, en er is pas een saldo als alles is voldaan. -/
theorem Klemschuld.verdeel_sluit (k : Klemschuld) (o : Nat) :
    (k.verdeel o).kosten + (k.verdeel o).naheffing + (k.verdeel o).saldo = o ∧ (k.verdeel o).saldo = o - k.teBetalen := by
  simp only [verdeel, teBetalen]; omega

/-- Zolang de kosten niet zijn gedekt, blijft de naheffing helemaal openstaan. -/
theorem Klemschuld.kostenEerst (k : Klemschuld) (o : Nat) (h : o ≤ k.kostenKlem + k.kostenBewaring) : (k.verdeel o).naheffing = 0 := by
  simp only [verdeel]; omega

/-- Art. 235 lid 12: wie recht heeft op het saldo: de oude eigenaar gedurende drie jaar na de verkoop, daarna de gemeente. -/
@[artikel "235" 12]
def art235_saldoVoorEigenaar (verkocht dag : Dag) : Bool := decide (dag ≤ Kalender.jarenLater verkocht 3)

/-- Wat een algemene maatregel van bestuur, de verordening en de heffingsambtenaar regelen (art. 235 lid 13–15). -/
@[artikel "235" 13, artikel "235" 14, artikel "235" 15]
inductive Klemregel where
  /-- Lid 13: hoe de kosten worden berekend. -/
  | berekeningKosten
  /-- Lid 13: tot welk bedrag. -/
  | bedragKosten
  /-- Lid 14: de kosten in dit geval, bij voor bezwaar vatbare beschikking. -/
  | kostenInGeval
  /-- Lid 15: overbrengen, bewaren, verkopen en het register. -/
  | uitvoeringEnRegister
  deriving DecidableEq, Repr

/-- Waar een regel over de wielklem staat (art. 235 lid 13–15). -/
@[artikel "235" 13, artikel "235" 14, artikel "235" 15]
inductive Klemregelgever where
  | amvb | bijOfKrachtensAmvb | verordening | heffingsambtenaar
  deriving DecidableEq, Repr

@[inherit_doc Klemregelgever, artikel "235" 13, artikel "235" 14, artikel "235" 15]
def Klemregel.door : Klemregel → Klemregelgever
  | .berekeningKosten => .amvb
  | .bedragKosten => .verordening
  | .kostenInGeval => .heffingsambtenaar
  | .uitvoeringEnRegister => .bijOfKrachtensAmvb

/-- Wat de heffingsambtenaar bij wegslepen bijhoudt (art. 235 lid 5, 6 en 7). -/
@[artikel "235" 5, artikel "235" 6, artikel "235" 7]
def art235_zorgvuldig (procesverbaal inRegister zorgVoorBewaring : Bool) : Bool := procesverbaal && inRegister && zorgVoorBewaring

/-- Art. 235 lid 16: de gemeente vergoedt aantoonbare schade door de klem, het overbrengen of het bewaren. Schuld is niet nodig. -/
@[artikel "235" 16]
def art235_lid16_vergoeding (aantoonbaarDaardoor _schuldGemeente : Bool) (schade : Nat) : Nat := if aantoonbaarDaardoor then schade else 0

end Wetgeving.Gemeentewet
