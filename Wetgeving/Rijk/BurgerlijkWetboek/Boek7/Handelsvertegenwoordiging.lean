import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Agentuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagStaandeVoet

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 10: handelsvertegenwoordigers (art. 7:687 tot en met 7:689)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De handelsvertegenwoordiger doet hetzelfde werk als een handelsagent (`Agentuur.lean`), maar is in dienst. Een deel van de regels over de agentuur geldt ook voor hem.

**Lezingen.**
1. *Zwijgen is vrijheid (7:688).* Van een lid dat volgens lid 1 geldt maar in lid 2 tot en met 4 niet voorkomt, mogen partijen afwijken: art. 7:431 lid 3 en 7:432 lid 1 en 2. Andere lezing: voor art. 7:432 lid 2 geldt via lid 1 ook het verbod van art. 7:445 lid 1; dat artikel staat niet in de opsomming van lid 1.
2. *Slechts schriftelijk (7:688 lid 4).* Ook een collectieve arbeidsovereenkomst is op schrift gesteld. De tekst zegt "schriftelijk" en niet "bij schriftelijke overeenkomst", zoals titel 10 elders. Andere lezing: alleen een afspraak tussen de patroon en de handelsvertegenwoordiger zelf. Een regeling van een bestuursorgaan noemt dit lid niet.
3. *Regelmatige opzegging (7:689).* De regel geldt voor de vergoeding van art. 7:672 lid 11 en die van art. 7:677 lid 2 en 3. Ook bij een contract dat niet tussentijds kan worden opgezegd, wordt zo gerekend (art. 7:677 lid 3 onder b). Andere lezing: alleen waar een opzegtermijn geldt.
4. *Aan welke voorwaarde het recht op provisie hangt (7:688 met 7:426, 7:431 en 7:432).* Art. 7:431 lid 1 zegt voor welke overeenkomsten er provisie is, art. 7:426 lid 2 wat er gebeurt als zij niet worden uitgevoerd, en art. 7:432 lid 2 dat die voorwaarde uitdrukkelijk moet zijn gemaakt.

**Invoer.** Welk bedrag aan provisie per maand de rechter aanhoudt: art. 7:689 noemt de factoren en geen formule.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat het is (art. 7:687) -/

/-- Een overeenkomst om te bemiddelen, met wat art. 7:687 erover wil weten. -/
@[artikel "7:687"]
structure Vertegenwoordigingsafspraak where
  contract : Contract
  /-- Hij verbindt zich "bij de totstandkoming van overeenkomsten bemiddeling te verlenen". Dat hij die ook sluit, is "eventueel". -/
  bemiddeling : Bool := true
  /-- Het loon bestaat "geheel of gedeeltelijk uit provisie". -/
  provisieloon : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:687: is dit een overeenkomst van handelsvertegenwoordiging? Zij "is een arbeidsovereenkomst". -/
@[artikel "7:687"]
def art7_687_handelsvertegenwoordiging (v : Vertegenwoordigingsafspraak) : Bool := art7_610_arbeidsovereenkomst v.contract && v.bemiddeling && v.provisieloon

/-- **Een handelsvertegenwoordiger is werknemer en nooit handelsagent.** Hetzelfde werk voor dezelfde provisie is agentuur als hij niet in dienst is. Een verkoper met alleen een vast loon is een gewone werknemer. -/
theorem art7_687_geenAgent (v : Vertegenwoordigingsafspraak) (h : art7_687_handelsvertegenwoordiging v = true) (b : Bool) :
    art7_610_arbeidsovereenkomst v.contract = true ∧ art7_428_lid1_agentuur v.contract b = false ∧ art7_687_handelsvertegenwoordiging { v with provisieloon := false } = false ∧ art7_687_handelsvertegenwoordiging { v with bemiddeling := false } = false := by
  simp only [art7_687_handelsvertegenwoordiging, Bool.and_eq_true] at h
  have a := h.1.1
  refine ⟨a, ?_, by simp [art7_687_handelsvertegenwoordiging], by simp [art7_687_handelsvertegenwoordiging]⟩
  cases k : art7_428_lid1_agentuur v.contract b with
  | false => rfl
  | true =>
    simp only [art7_428_lid1_agentuur, Bool.and_eq_true] at k
    have o := art7_425_is_opdracht _ _ k.1
    unfold art7_400_opdracht at o
    split at o <;> simp_all

/-- **Het verschil tussen de twee is het woord "ondergeschikt".** -/
theorem art7_687_inDienst (t : Tegenprestatie) (h : t ≠ .geen) : let c (inDienst : Bool) : Contract := ⟨.werk .dienst inDienst .onbepaald, t⟩
    art7_687_handelsvertegenwoordiging { contract := c true } = true ∧ art7_428_lid1_agentuur (c true) true = false ∧
    art7_687_handelsvertegenwoordiging { contract := c false } = false ∧ art7_428_lid1_agentuur (c false) true = true := by cases t <;> simp_all <;> decide

/-! ## Welke regels over de agentuur ook gelden (art. 7:688) -/

/-- Een lid van een artikel over de bemiddeling of de agentuur. Art. 7:434 heeft geen leden; dat is hier lid 1. -/
@[artikel "7:688" 1]
structure Agentuurlid where
  artikel : Nat
  lid : Nat
  deriving DecidableEq, Repr

/-- Art. 7:688 lid 1: wat "van overeenkomstige toepassing" is. Van art. 7:430 alleen "leden 2 tot en met 4". -/
@[artikel "7:688" 1]
def art7_688_lid1_toepasselijk : List Agentuurlid :=
  [⟨426, 1⟩, ⟨426, 2⟩, ⟨429, 1⟩, ⟨429, 2⟩, ⟨429, 3⟩, ⟨429, 4⟩, ⟨430, 2⟩, ⟨430, 3⟩, ⟨430, 4⟩, ⟨431, 1⟩, ⟨431, 2⟩, ⟨431, 3⟩, ⟨432, 1⟩, ⟨432, 2⟩, ⟨432, 3⟩, ⟨433, 1⟩, ⟨433, 2⟩, ⟨433, 3⟩, ⟨433, 4⟩, ⟨434, 1⟩]

/-- Art. 7:688 lid 2: hiervan "kan niet worden afgeweken". -/
@[artikel "7:688" 2]
def art7_688_lid2_dwingend : List Agentuurlid := [⟨426, 2⟩, ⟨429, 1⟩, ⟨429, 2⟩, ⟨429, 3⟩, ⟨429, 4⟩, ⟨430, 2⟩, ⟨430, 3⟩, ⟨430, 4⟩, ⟨431, 2⟩, ⟨433, 1⟩, ⟨433, 2⟩, ⟨433, 3⟩, ⟨433, 4⟩]

/-- Art. 7:688 lid 3: hiervan "kan niet ten nadele van de handelsvertegenwoordiger worden afgeweken". -/
@[artikel "7:688" 3]
def art7_688_lid3_nietTenNadele : List Agentuurlid := [⟨432, 3⟩, ⟨434, 1⟩]

/-- Art. 7:688 lid 4: hiervan "kan slechts schriftelijk ten nadele van de handelsvertegenwoordiger worden afgeweken". -/
@[artikel "7:688" 4]
def art7_688_lid4_schriftelijk : List Agentuurlid := [⟨426, 1⟩, ⟨431, 1⟩]

/-- Art. 7:688: hoe dwingend een lid voor de handelsvertegenwoordiger is. `none`: het geldt voor hem niet. -/
@[artikel "7:688" 1, artikel "7:688" 2, artikel "7:688" 3, artikel "7:688" 4]
def Agentuurlid.bijVertegenwoordiger (l : Agentuurlid) : Option Arbeidsdwang :=
  if !art7_688_lid1_toepasselijk.contains l then none
  else if art7_688_lid2_dwingend.contains l then some (.dwingend none)
  else if art7_688_lid3_nietTenNadele.contains l then some .nooitTenNadele
  else if art7_688_lid4_schriftelijk.contains l then some (.tenNadeleAlleen [.schriftelijk, .cao] none)
  else some .regelend

/-- Waar dit lid in de opsomming van art. 7:445 lid 1 staat. -/
@[artikel "7:445" 1]
def Agentuurlid.absoluut (l : Agentuurlid) : Option AgentuurAbsoluut :=
  if l.artikel == 429 then some .art429 else if l.artikel == 430 then some .art430 else if l.artikel == 433 then some .art433
  else ([(⟨426, 2⟩, .art426Lid2), (⟨431, 2⟩, .art431Lid2), (⟨432, 2⟩, .art432Lid2)] : List (Agentuurlid × AgentuurAbsoluut)).lookup l

/-- Waar dit lid in de opsomming van art. 7:445 lid 2 staat. -/
@[artikel "7:445" 2]
def Agentuurlid.half (l : Agentuurlid) : Option AgentuurHalf := ([(⟨432, 3⟩, .art432Lid3), (⟨434, 1⟩, .art434)] : List (Agentuurlid × AgentuurHalf)).lookup l

/-- Art. 7:445: het gevolg van een beding dat bij een handelsagent van dit lid afwijkt. -/
@[artikel "7:445" 1, artikel "7:445" 2]
def Agentuurlid.bijAgent (l : Agentuurlid) (tenNadele : Bool) : Geldigheid := match l.absoluut, l.half with
  | some a, _ => art7_445_lid1 [a]
  | none, some h => art7_445_lid2 [h] tenNadele false
  | none, none => .geldig

/-- **Wat lid 2, 3 en 4 noemen, geldt ook volgens lid 1, en geen lid staat er twee keer in.** Zij zwijgen over drie leden: de verdeling met een voorganger (7:431 lid 3), het stilzwijgend aanvaarden van een order (7:432 lid 1) en de eis dat een voorwaarde uitdrukkelijk is gemaakt (7:432 lid 2).
De algemene plicht van 7:430 lid 1, de klantenvergoeding (7:442) en het concurrentiebeding van een agent (7:443) gelden voor de handelsvertegenwoordiger niet. -/
theorem art7_688_verdeling : let bijzonder := art7_688_lid2_dwingend ++ art7_688_lid3_nietTenNadele ++ art7_688_lid4_schriftelijk
    bijzonder.all art7_688_lid1_toepasselijk.contains = true ∧ bijzonder.Nodup ∧ art7_688_lid1_toepasselijk.Nodup ∧
    art7_688_lid1_toepasselijk.filter (!bijzonder.contains ·) = [⟨431, 3⟩, ⟨432, 1⟩, ⟨432, 2⟩] ∧ (∀ l ∈ [⟨430, 1⟩, ⟨435, 1⟩, ⟨442, 1⟩, ⟨443, 1⟩], Agentuurlid.bijVertegenwoordiger l = none) := by decide

/-- **Op papier is een handelsvertegenwoordiger op één punt slechter beschermd dan een handelsagent.** De regel dat een beding over de uitvoering uitdrukkelijk moet zijn (7:432 lid 2), is alleen voor de agent dwingend. Zonder papier is hij juist beter beschermd: afwijken van zijn recht op loon en provisie (7:426 lid 1 en 7:431 lid 1) kan dan niet, bij de agent wel.
Voor een cao is het net als op papier. -/
theorem art7_688_en_7_445 : let anders (b : Afspraakbron) (nadeel : Bool) := art7_688_lid1_toepasselijk.filter fun l => l.bijVertegenwoordiger.map (·.beding b nadeel) != some (l.bijAgent nadeel)
    anders .schriftelijk true = [⟨432, 2⟩] ∧ anders .cao true = [⟨432, 2⟩] ∧ anders .mondeling true = [⟨426, 1⟩, ⟨431, 1⟩, ⟨432, 2⟩] ∧ anders .bestuursorgaan true = anders .mondeling true ∧ anders .mondeling false = [⟨432, 2⟩] ∧
    Agentuurlid.bijAgent ⟨432, 2⟩ true = .nietig ∧ Agentuurlid.bijAgent ⟨430, 1⟩ true = .nietig := by decide

/-- **Drie graden.** Een andere opgave van de provisie is nietig, ook als zij gunstiger is. Later betalen dan de opgave is vernietigbaar, eerder betalen mag. Minder provisie dan de wet geeft, kan alleen op papier. -/
theorem art7_688_graden (b : Afspraakbron) : let g (a l : Nat) (nadeel : Bool) := (Agentuurlid.bijVertegenwoordiger ⟨a, l⟩).map (·.beding b nadeel)
    g 433 1 true = some .nietig ∧ g 433 1 false = some .nietig ∧ g 434 1 true = some .vernietigbaar ∧ g 434 1 false = some .geldig ∧ g 432 3 true = some .vernietigbaar ∧
    g 431 1 true = some (if b = .schriftelijk ∨ b = .cao then .geldig else .vernietigbaar) ∧ g 431 1 false = some .geldig ∧ g 432 1 true = some .geldig := by cases b <;> decide

/-! ## Provisie van de handelsvertegenwoordiger (art. 7:688 lid 1) -/

/-- Art. 7:688 lid 1 met 7:426, 7:431 lid 1 en 7:432 lid 2: heeft de handelsvertegenwoordiger recht op provisie voor een overeenkomst die tijdens zijn dienstverband tot stand kwam? `uitvoering`: hoe het ging, als de provisie van de uitvoering afhankelijk is gesteld; `uitdrukkelijk`: dat beding is uitdrukkelijk gemaakt. Zonder dat telt het niet. -/
@[artikel "7:688" 1]
def art7_688_provisie (v : Vertegenwoordigingsafspraak) (grond : Provisiegrond) (uitvoering : Option Uitvoering426) (uitdrukkelijk : Bool) : Bool :=
  art7_426_loon (art7_687_handelsvertegenwoordiging v) (art7_431_lid1_recht true grond) (if art7_432_lid2_uitdrukkelijk uitvoering.isSome uitdrukkelijk then uitvoering else none)

/-- **Levert de patroon niet, dan krijgt de handelsvertegenwoordiger toch zijn provisie**, tenzij uitdrukkelijk is afgesproken dat zij van de levering afhangt en het uitblijven niet aan de patroon ligt. Een order uit zijn eigen gebied telt mee, ook als een ander hem binnenhaalde. Zonder handelsvertegenwoordiging geldt dit niet. -/
theorem art7_688_provisie_gevallen (t : Bool) (u : Option Uitvoering426) : let v : Vertegenwoordigingsafspraak := { contract := ⟨.werk .dienst true .onbepaald, .geld⟩ }; let g : Provisiegrond := { klantenkringOfGebied := true }
    art7_688_provisie v g (some (.nietUitgevoerd t)) true = t ∧ art7_688_provisie v g u false = true ∧ art7_688_provisie v g (some .nogNiet) true = false ∧ art7_688_provisie v g none true = true ∧
    art7_688_provisie v { g with geenAlleenrecht := true } u false = false ∧ art7_688_provisie { v with provisieloon := false } g u false = false := by
  cases t <;> rcases u with _ | _ | _ | _ | _ <;> decide

/-! ## Loon over de tijd na een onregelmatig einde (art. 7:689) -/

/-- Wat de rechter aan provisie per maand aanhoudt, en waarmee hij rekening hield. -/
@[artikel "7:689"]
structure Provisieschatting where
  /-- In centen per maand. -/
  perMaand : Nat
  /-- "de in de voorafgaande tijd verdiende provisie" -/
  verdiendeProvisie : Bool := true
  /-- "alle andere ter zake in acht te nemen factoren" -/
  andereFactoren : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:689: het loon waarmee voor de tijd na het einde wordt gerekend: het vaste deel en de geschatte provisie. `none`: er is niet met alles rekening gehouden wat het artikel noemt, met dezelfde woorden als art. 7:435 lid 2 voor de handelsagent. -/
@[artikel "7:689"]
def Provisieschatting.loon (p : Provisieschatting) (vast : List (Loonvorm × Nat)) : Option (List (Loonvorm × Nat)) := if art7_435_lid2_factoren p.verdiendeProvisie p.andereFactoren then some ((.geld, p.perMaand) :: vast) else none

/-- Art. 7:689 met 7:672 lid 11: de vergoeding van wie te vroeg opzegt, in delen van een cent. -/
@[artikel "7:689", artikel "7:672" 11]
def Opzeghandeling.vergoedingMetProvisie (h : Opzeghandeling) (vast : List (Loonvorm × Nat)) (p : Provisieschatting) : Option Nat := (p.loon vast).map fun l => h.vergoeding (inGeldVastgesteld l)

/-- Art. 7:689 met 7:677 lid 2 en 3: de vergoeding van wie door opzet of schuld de dringende reden gaf, voordat de rechter haar bijstelt. In `z.loon` staat het vaste deel. Ook `none` als het einde van het contract niet bekend is. -/
@[artikel "7:689", artikel "7:677" 3]
def Staandevoetzaak.vergoedingMetProvisie (z : Staandevoetzaak) (p : Provisieschatting) : Option Nat := (p.loon z.loon).bind fun l => { z with loon := l }.vergoedingLid2 none

/-- **De provisie telt gewoon mee als loon**, naast het vaste deel. Wie de provisie of een andere factor vergeet, heeft het bedrag niet goed vastgesteld. -/
theorem art7_689_optelling (h : Opzeghandeling) (vast : List (Loonvorm × Nat)) (n : Nat) (a : Bool) :
    h.vergoedingMetProvisie vast { perMaand := n } = some (h.vergoeding (n + inGeldVastgesteld vast)) ∧
    h.vergoedingMetProvisie vast { perMaand := n, verdiendeProvisie := false, andereFactoren := a } = none ∧ h.vergoedingMetProvisie vast { perMaand := n, verdiendeProvisie := a, andereFactoren := false } = none := by
  refine ⟨rfl, ?_, ?_⟩ <;> cases a <;> rfl

/-- **Een verkoper met € 1.000 vast en € 2.000 provisie per maand die twee maanden te vroeg wordt ontslagen, krijgt € 6.000.** Wordt hij op 15 januari door zijn eigen schuld op staande voet ontslagen, dan is hij zelf het loon tot en met 30 april kwijt. -/
theorem art7_689_bedragen : let h : Opzeghandeling := { geval := voorbeeldOpzegging .werkgever ⟨2016, 1, 1⟩ ⟨2026, 1, 15⟩, tegen := Datum.nr ⟨2026, 2, 28⟩ }
    h.vergoedingMetProvisie [(.geld, 100000)] { perMaand := 200000 } = some (600000 * loonnoemer) ∧
    { voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2016, 1, 1⟩ } true with loon := [(.geld, 110000)] }.vergoedingMetProvisie { perMaand := 200000 } = some (1090000 * loonnoemer) := by decide +kernel

/-- **"In afwijking van artikel 618".** Wie alleen provisie krijgt, heeft geen vastgesteld bedrag per maand. Art. 7:618 zou dan kijken naar het gebruikelijke loon op de dag van het contract, wat hij daarna ook verdiende. Art. 7:689 kijkt naar wat hij verdiende. -/
theorem art7_689_afwijking_618 (gebruikelijk : Nat) (gesloten : Dag) (b n : Nat) (h : Opzeghandeling) : h.vergoeding (art7_618_loon none (fun _ => some gebruikelijk) gesloten b) = h.vergoeding gebruikelijk ∧
    h.vergoedingMetProvisie [] { perMaand := n } = some (h.vergoeding n) := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
