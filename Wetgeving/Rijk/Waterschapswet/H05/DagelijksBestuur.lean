import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H03.Wethouders
import Wetgeving.Rijk.Waterschapswet.H04.Vergadering

/-!
# Waterschapswet, hoofdstuk V: het dagelijks bestuur (art. 40–44k en 173)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Het waterschap kent geen dualisme: dagelijks bestuurders komen uit het algemeen bestuur en blijven daar lid van. Art. 43 is vervallen; art. 45 staat in `H04/Vergadering.lean`.
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 40 en 41: samenstelling, benoeming en einde -/

/-- Art. 40 lid 1 en 2: mag het dagelijks bestuur dit aantal leden hebben? De voorzitter telt mee. `grenzen`: het laagste en hoogste aantal uit het reglement, als dat ze noemt. -/
@[artikel "40" 1, artikel "40" 2]
def art40_aantalMag (andereLeden : Nat) (grenzen : Option (Nat × Nat)) : Bool := grenzen.all fun (laagste, hoogste) => decide (laagste ≤ andereLeden + 1) && decide (andereLeden + 1 ≤ hoogste)

/-- Zonder grens in het reglement kiest het algemeen bestuur zelf; met een grens telt de voorzitter mee. -/
theorem art40_grenzen (n : Nat) : art40_aantalMag n none = true ∧ art40_aantalMag 4 (some (3, 5)) = true ∧ art40_aantalMag 5 (some (3, 5)) = false ∧ art40_aantalMag 1 (some (3, 5)) = false ∧ art40_aantalMag 2 (some (3, 5)) = true := ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- De benoeming van een dagelijks bestuurder (art. 41 lid 1–3). -/
@[artikel "41" 1, artikel "41" 2, artikel "41" 3]
structure BenoemingDB where
  /-- Lid 1: verklaring omtrent het gedrag. -/
  vog : Option WetJustitieleEnStrafvorderlijkeGegevens.Verklaring
  /-- Lid 2: hij is lid van het algemeen bestuur. -/
  lidAlgemeenBestuur : Bool
  /-- Lid 2: er is gestemd, en de stemming was geheim. -/
  gestemd : Bool
  geheim : Bool
  /-- Lid 3: het reglement laat ontheffing toe, en gedeputeerde staten verleenden haar. -/
  reglementLaatOntheffingToe : Bool := false
  ontheffing : Bool := false
  /-- Lid 3: hij is ombudsman of lid van de ombudscommissie. -/
  ombudsman : Bool := false
  deriving DecidableEq, Repr

/-- Art. 41 lid 1–3: is de benoeming door het algemeen bestuur op deze dag geldig? -/
@[artikel "41" 1, artikel "41" 2, artikel "41" 3]
def BenoemingDB.geldig (b : BenoemingDB) (dag : Dag) : Bool :=
  b.vog.any (WetJustitieleEnStrafvorderlijkeGegevens.vogOpgesteldBinnen 3 · dag) && (b.geheim || !b.gestemd) && (b.lidAlgemeenBestuur || (b.reglementLaatOntheffingToe && b.ontheffing && !b.ombudsman))

/-- **Een dagelijks bestuurder komt uit het algemeen bestuur, tenzij én het reglement én gedeputeerde staten iemand van buiten toelaten.** Elke eis telt; een verklaring van ouder dan drie maanden is te oud. -/
theorem benoemingDB_elkeEis (l g h r o m : Bool) : let v : WetJustitieleEnStrafvorderlijkeGegevens.Verklaring := ⟨.minister, true, true, Datum.nr ⟨2027, 2, 1⟩⟩; let d := Datum.nr ⟨2027, 4, 1⟩
    (BenoemingDB.mk (some v) l g h r o m).geldig d = ((h || !g) && (l || (r && o && !m))) ∧ ({ vog := none, lidAlgemeenBestuur := true, gestemd := false, geheim := false } : BenoemingDB).geldig d = false ∧ ({ vog := some v, lidAlgemeenBestuur := true, gestemd := false, geheim := false } : BenoemingDB).geldig (Datum.nr ⟨2027, 5, 2⟩) = false := by
  refine ⟨?_, rfl, by decide +kernel⟩
  have : WetJustitieleEnStrafvorderlijkeGegevens.vogOpgesteldBinnen 3 ⟨.minister, true, true, Datum.nr ⟨2027, 2, 1⟩⟩ (Datum.nr ⟨2027, 4, 1⟩) = true := by decide +kernel
  simp [BenoemingDB.geldig, this]

/-- Art. 41 lid 4 onder a: de dag waarop ten minste de helft van het te benoemen aantal is benoemd en dat heeft aanvaard. `aanvaard`: op volgorde van dag. -/
@[artikel "41" 4]
def helftAanvaard (teBenoemen : Nat) (aanvaard : List Dag) : Option Dag := aanvaard[(teBenoemen + 1) / 2 - 1]?

/-- Art. 41 lid 4: de dag waarop het oude dagelijks bestuur na de verkiezing aftreedt. Interpretatiekeuze: "a … en b" is "wat het eerst komt": zodra de helft er is, en hoe dan ook binnen drie maanden na het begin van de zittingsduur. Letterlijk zouden
beide moeten gelden; dan had onderdeel b geen zin als de helft er al is. -/
@[artikel "41" 4]
def art41_lid4_aftreden (teBenoemen : Nat) (aanvaard : List Dag) (beginZitting : Dag) : Dag :=
  let uiterlijk := Kalender.maandenLater beginZitting 3
  ((helftAanvaard teBenoemen aanvaard).map (min uiterlijk)).getD uiterlijk

/-- Art. 41 lid 5: mag het algemeen bestuur dagelijks bestuurders ontslaan? Als zij het vertrouwen niet meer hebben; de voorzitter niet, die ontslaat alleen de Kroon (art. 46). -/
@[artikel "41" 5]
def art41_lid5_magOntslaan (vertrouwenVerloren isVoorzitter : Bool) : Bool := vertrouwenVerloren && !isVoorzitter

/-- Art. 41 lid 5: moet hij vooraf worden gehoord? Nee: art. 4:8 Awb "is niet van toepassing". -/
@[artikel "41" 5]
def art41_lid5_moetHoren (b : Awb.Art4_8_Belanghebbende) : Bool := (fun artikel4_8Geldt => artikel4_8Geldt && Awb.art4_8_horen b) false

/-- **Ook hier kan een bestuurder zonder gesprek worden ontslagen**, maar de voorzitter kan het algemeen bestuur niet wegsturen. -/
theorem art41_lid5_ontslag (v w : Bool) : (∃ b : Awb.Art4_8_Belanghebbende, Awb.art4_8_horen b = true ∧ art41_lid5_moetHoren b = false) ∧ art41_lid5_magOntslaan v true = false ∧ art41_lid5_magOntslaan w false = w :=
  ⟨⟨{ bedenkingenVerwacht := true, steuntOpZijnGegevens := true, nietZelfVerstrekt := true }, by decide⟩, by simp [art41_lid5_magOntslaan], by simp [art41_lid5_magOntslaan]⟩

/-- Art. 41 lid 6: treedt de voorzitter in de plaats van het dagelijks bestuur? Als er minder dan de helft van het vastgestelde aantal in functie is. -/
@[artikel "41" 6]
def art41_lid6_voorzitterVervangt (vastgesteld inFunctie : Nat) : Bool := decide (2 * inFunctie < vastgesteld)

/-- Van vijf leden moeten er drie overblijven. Komt er na de verkiezing binnen drie maanden geen nieuw bestuur, dan vertrekt het oude toch, en bestuurt de voorzitter alleen. -/
theorem art41_overgang : let begin_ := Datum.nr ⟨2027, 3, 31⟩
    art41_lid6_voorzitterVervangt 5 3 = false ∧ art41_lid6_voorzitterVervangt 5 2 = true ∧ art41_lid6_voorzitterVervangt 4 2 = false ∧ art41_lid4_aftreden 4 [begin_ + 20, begin_ + 30, begin_ + 40] begin_ = begin_ + 30 ∧
    art41_lid4_aftreden 5 [begin_ + 20, begin_ + 30, begin_ + 40] begin_ = begin_ + 40 ∧ art41_lid4_aftreden 5 [] begin_ = Datum.nr ⟨2027, 6, 30⟩ ∧ art41_lid4_aftreden 1 [begin_ + 200] begin_ = Datum.nr ⟨2027, 6, 30⟩ := by decide +kernel

/-! ## Art. 41a–41c: verlof en vervanging -/

/-- Art. 41a lid 1–3 en 5: moet het dagelijks bestuur het verlof verlenen? Bij zwangerschap zes tot vier weken voor de vermoedelijke bevalling, bij ziekte van meer dan acht weken, ten hoogste drie keer per zittingsperiode. De voorzitter kan het namens
een zieke vragen als vervanging dringend nodig is. -/
@[artikel "41a" 1, artikel "41a" 2, artikel "41a" 3, artikel "41a" 5]
def art41a_toewijzen (v : Gemeentewet.Verlofverzoek) (verklaringBijgevoegd : Bool) (alVerleend : Nat) : Bool :=
  verklaringBijgevoegd && decide (alVerleend < 3) && match v with
    | .zwangerschap ingang bevalling => decide (ingang + weken 4 ≤ bevalling) && decide (bevalling ≤ ingang + weken 6)
    | .ziekte lang doorVoorzitter nietInStaat dringend => lang && (!doorVoorzitter || (nietInStaat && dringend))

/-- Art. 41a lid 4 en 41c lid 2: verlof en vervanging eindigen als zestien weken zijn verstreken. -/
@[artikel "41a" 4, artikel "41c" 2]
def art41a_lid4_einde (ingang : Dag) : Dag := ingang + weken 16

/-- Art. 41b lid 1: het dagelijks bestuur beslist uiterlijk op de veertiende dag na indiening. -/
@[artikel "41b" 1]
def art41b_uiterlijk (indiening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag indiening (.dagen 14)

/-- Art. 41b lid 2: de beslissing volgt de verklaring en noemt de dag van ingang. -/
@[artikel "41b" 2]
def art41b_lid2_inOrde (volgtVerklaring noemtIngangsdag : Bool) : Bool := volgtVerklaring && noemtIngangsdag

/-- Art. 41c lid 1 en 3: mag het aantal bestuurders met vervangers erbij? Art. 40 geldt niet voor de vervanger: hij telt niet mee voor de grenzen. Valt hij uit, dan kan er voor de rest van het verlof een nieuwe komen. -/
@[artikel "41c" 1, artikel "41c" 3]
def art41c_aantalMag (andereLeden : Nat) (grenzen : Option (Nat × Nat)) (vervangers metVerlof : Nat) : Bool := art40_aantalMag andereLeden grenzen && decide (vervangers ≤ metVerlof)

/-- Een vol dagelijks bestuur kan bij verlof tijdelijk een lid extra hebben, zonder verlof niet. -/
theorem art41c_vervanger (a b : Bool) : art41c_aantalMag 4 (some (3, 5)) 1 1 = true ∧ art41c_aantalMag 5 (some (3, 5)) 0 1 = false ∧ art41c_aantalMag 4 (some (3, 5)) 1 0 = false ∧ art41b_lid2_inOrde a b = (a && b) := by cases a <;> cases b <;> decide

/-! ## Art. 42: vergaderen achter gesloten deuren -/

/-- Art. 42: het dagelijks bestuur vergadert besloten, tenzij het zelf (bijvoorbeeld in zijn reglement van orde) anders bepaalt. -/
@[artikel "42" 1, artikel "42" 2]
def art42_besloten (bepaaltOpenbaar : Bool) : Bool := !bepaaltOpenbaar

/-- Zonder nader besluit is het algemeen bestuur openbaar en het dagelijks bestuur besloten. -/
theorem art42_omgekeerd (d o : Bool) : art35_besloten d false = false ∧ art42_besloten false = true ∧ art42_besloten o = !o := by cases d <;> cases o <;> decide

/-! ## Art. 44–44k: bezoldiging en nevenfuncties -/

/-- Art. 44 lid 1–6 en 48 lid 4–6: de bestemming van een inkomst van een dagelijks bestuurder of de voorzitter. Wat uit een ambtshalve nevenfunctie komt, gaat naar de waterschapskas (`gemeentekas`); andere inkomsten worden verrekend, behalve bij een
dagelijks bestuurder in deeltijd. -/
@[artikel "44" 1, artikel "44" 2, artikel "44" 3, artikel "44" 4, artikel "44" 5, artikel "44" 6, artikel "48" 4, artikel "48" 5, artikel "48" 6, artikel "49" 3]
def bestemming (deeltijd : Bool) : Gemeentewet.Inkomst → Gemeentewet.Bestemming
  | .bezoldiging | .krachtensWet => .behouden
  | .overigTenLasteVanGemeente => .nietToegestaan
  | .ambtshalveNevenfunctie => .gemeentekas
  | .andereNevenfunctie => if deeltijd then .behouden else .verrekend

vereist WetSchadeloosstellingLedenTweedeKamer art "3" voor bestemming omdat "hoe andere inkomsten worden verrekend"

/-- Art. 44 lid 7 en 48 lid 7: naar welk lid van het eigen artikel de regels over de opgave van inkomsten verwijzen: beide "bedoeld in het zesde lid". -/
@[artikel "44" 7, artikel "48" 7]
def opgaveVerwijstNaar : Nat := 6

/-- De leden van art. 44 en 48 die zeggen welke inkomsten worden verrekend. -/
@[artikel "44" 5, artikel "48" 6]
def verrekeningInLid (voorzitter : Bool) : Nat := if voorzitter then 6 else 5

/-- **De plicht om inkomsten op te geven raakt in art. 44 letterlijk de verkeerde groep.** Lid 7 wijst naar lid 6, over wie in deeltijd werkt en niets hoeft te verrekenen; bedoeld is lid 5. In art. 48, voor de voorzitter, klopt hetzelfde nummer. -/
@[verkeerdeVerwijzing in "44" lid 7, staat "44" lid 6, bedoeld "44" lid 5]
theorem art44_lid7_verwijzing : opgaveVerwijstNaar ≠ verrekeningInLid false ∧ opgaveVerwijstNaar = verrekeningInLid true ∧ bestemming true .andereNevenfunctie = .behouden ∧ bestemming false .andereNevenfunctie = .verrekend := by decide

/-- Art. 44 lid 1 en 7, 48 lid 7 en 49 lid 1: wat bij AMvB wordt geregeld. Alleen over bijzondere kosten hoeft het niet. -/
@[artikel "44" 1, artikel "44" 7, artikel "48" 7]
def rechtspositieregels : List (String × Grondwet.Opdracht) :=
  [("bezoldiging", ⟨.bijOfKrachtens, true⟩), ("kosten en voorzieningen", ⟨.bijOfKrachtens, false⟩), ("opgave van neveninkomsten", ⟨.bijOfKrachtens, true⟩)]

/-- Zonder algemene maatregel van bestuur is er geen bezoldiging; een vergoeding van bijzondere kosten mag ontbreken. -/
theorem rechtspositieregels_verplicht : rechtspositieregels.map (fun r => r.2.nageleefd none) = [false, true, false] ∧ rechtspositieregels.all (fun r => r.2.nageleefd (some .krachtensWet)) = true := by decide

/-- Art. 44a, 44i en 44j: waarop beslag mogelijk is, ook bij een vordering van de ontvanger; een kostenvergoeding telt niet mee, en een uitkering na het ambt of aan nabestaanden geldt als bezoldiging. -/
@[artikel "44a" 1, artikel "44a" 2, artikel "44i", artikel "44j"]
def voorBeslag (b : Gemeentewet.Bezoldiging) : Nat := b.bedrag - b.beslagvrijeVoet

vereist WetboekVanBurgerlijkeRechtsvordering art "475c" voor voorBeslag omdat "de beslagvrije voet"
vereist Invorderingswet1990 art "19" voor voorBeslag omdat "invordering bij een derde geldt als beslag"

/-- Art. 44b en 44c: wat het waterschap met de bezoldiging kan verrekenen: niet meer dan waarop beslag kan, maar voor huisvesting of voeding ook uit de beslagvrije voet. -/
@[artikel "44b", artikel "44c" 1, artikel "44c" 2, artikel "44c" 3]
def verrekenbaar (b : Gemeentewet.Bezoldiging) (schuld huisvestingOfVoeding : Nat) : Nat := min schuld (voorBeslag b) + min huisvestingOfVoeding (min b.bedrag b.beslagvrijeVoet)

/-- De verschuldigde bezoldiging wordt nooit meer dan geheel verrekend, en een gewone schuld laat de beslagvrije voet staan. -/
theorem verrekenbaar_grenzen (b : Gemeentewet.Bezoldiging) (s h : Nat) : verrekenbaar b s h ≤ b.bedrag ∧ verrekenbaar b s 0 ≤ voorBeslag b ∧ verrekenbaar ⟨3000, 1800, 0⟩ 5000 0 = 1200 ∧ verrekenbaar ⟨3000, 1800, 0⟩ 5000 300 = 1500 := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;> simp only [verrekenbaar, voorBeslag] <;> omega

/-- Art. 44d: de korting voor een schuldeiser: bij erkenning, een onherroepelijke uitspraak of een authentieke akte, en niet naast beslag, faillissement, surseance of schuldsanering. -/
@[artikel "44d" 1, artikel "44d" 2, artikel "44d" 3]
def korting (b : Gemeentewet.Bezoldiging) (k : Gemeentewet.Korting) (vordering : Nat) : Nat :=
  if !k.beslagOfInsolventie && (k.erkend || k.onherroepelijkeUitspraak || k.authentiekeAkte) then min vordering (voorBeslag b) else 0

/-- Elk van de drie bewijzen is genoeg, en beslag gaat altijd voor. -/
theorem korting_bewijs (e u a : Bool) : let b : Gemeentewet.Bezoldiging := ⟨3000, 1800, 0⟩
    korting b ⟨e, u, a, false⟩ 500 = (if e || u || a then 500 else 0) ∧ korting b ⟨e, u, a, true⟩ 500 = 0 ∧ korting b ⟨true, false, false, false⟩ 5000 = 1200 := by cases e <;> cases u <;> cases a <;> decide

/-- Art. 44e en 44f: bij beslag, verrekening en korting samen krijgt schuldeiser `i` zijn deel naar evenredigheid, naar beneden afgerond. -/
@[artikel "44e", artikel "44f"]
def art44f_deel (beschikbaar : Nat) (schulden : List Nat) (i : Nat) : Nat := beschikbaar * schulden.getD i 0 / schulden.sum

vereist WetboekVanBurgerlijkeRechtsvordering art "475b" lid 2 voor art44f_deel omdat "samenloop van beslagen"

/-- Art. 44g lid 1: overdracht of verpanding geldt alleen voor het deel waarop beslag kan. -/
@[artikel "44g" 1]
def overdraagbaar (b : Gemeentewet.Bezoldiging) (overgedragen : Nat) : Nat := min overgedragen (voorBeslag b)

/-- Art. 44g lid 2 en 44h: bevrijdt betaling aan een gemachtigde het waterschap? Bij een schriftelijke volmacht, en na het einde daarvan alleen als de opdracht niet meer op tijd kon worden ingetrokken. -/
@[artikel "44g" 2, artikel "44h"]
def betalingAanGemachtigdeBevrijdt (schriftelijk geeindigd nogTijdigInTeTrekken : Bool) : Bool := schriftelijk && !(geeindigd && nogTijdigInTeTrekken)

/-- Drie schuldeisers delen naar verhouding; niemand kan meer van zijn bezoldiging weggeven dan een deurwaarder had kunnen halen. -/
theorem bezoldiging_delen (b : Gemeentewet.Bezoldiging) (x : Nat) (s e t : Bool) : [0, 1, 2].map (art44f_deel 1200 [1000, 2000, 3000]) = [200, 400, 600] ∧ overdraagbaar b x ≤ voorBeslag b ∧ overdraagbaar b x ≤ x ∧
    betalingAanGemachtigdeBevrijdt s e t = (s && !(e && t)) := ⟨by decide, Nat.min_le_right .., Nat.min_le_left .., rfl⟩

/-- Art. 44k lid 1–4: de dagelijks bestuurder houdt zich aan de regels: niet ongewenst, gemeld en openbaar. Wie voltijds werkt, maakt ook de inkomsten openbaar. -/
@[artikel "44k" 1, artikel "44k" 2, artikel "44k" 3, artikel "44k" 4]
def art44k_inOrde (n : Gemeentewet.Nevenfunctie) (deeltijd : Bool) : Bool := !n.ongewenst && n.gemeld && n.openbaar && (deeltijd || n.inkomstenOpenbaar)

/-- Art. 48 lid 1–3: hetzelfde voor de voorzitter, die ook onpartijdig moet zijn. Een functie uit hoofde van het ambt hoeft hij niet te melden of openbaar te maken; deeltijd kent hij niet. -/
@[artikel "48" 1, artikel "48" 2, artikel "48" 3]
def art48_inOrde (n : Gemeentewet.Nevenfunctie) : Bool := !n.ongewenst && (n.ambtshalve || (n.gemeld && n.openbaar && n.inkomstenOpenbaar))

/-- Art. 44k lid 4 en 48 lid 3: inkomsten zijn uiterlijk 1 april na het kalenderjaar openbaar. -/
@[artikel "44k" 4, artikel "48" 3]
def inkomstenUiterlijk (kalenderjaar : Nat) : Datum := ⟨kalenderjaar + 1, 4, 1⟩

/-- Art. 44k lid 5 en 48 lid 3: inkomsten zijn het fiscale loon zonder de eindheffingsbestanddelen. -/
@[artikel "44k" 5, artikel "48" 3]
def inkomstenUitNevenfunctie (loon eindheffing : Nat) : Nat := loon - eindheffing

vereist WetOpDeLoonbelasting1964 art "9" voor inkomstenUitNevenfunctie omdat "wat loon is"
vereist WetOpDeLoonbelasting1964 art "31" voor inkomstenUitNevenfunctie omdat "de eindheffingsbestanddelen"

/-- **Een functie die bij het ambt hoort, moet de dagelijks bestuurder wel melden en de voorzitter niet.** Elke andere eis telt voor beiden. -/
theorem nevenfuncties_verschil (g m o i d : Bool) : art44k_inOrde ⟨g, true, m, o, i⟩ d = (!g && m && o && (d || i)) ∧ art48_inOrde ⟨g, true, m, o, i⟩ = !g ∧ art48_inOrde ⟨g, false, m, o, i⟩ = (!g && m && o && i) ∧ inkomstenUiterlijk 2026 = ⟨2027, 4, 1⟩ ∧
    inkomstenUitNevenfunctie 5000 400 = 4600 := by cases g <;> cases m <;> cases o <;> cases i <;> cases d <;> decide

/-! ## Art. 173: overgangsrecht van 2010 -/

/-- Art. 173: de leden die niet gelden voor wie op 10 maart 2010 al in het ambt zat en zonder onderbreking bleef. -/
@[artikel "173"]
def art173_uitgezonderd : List (String × List Nat) := [("44", [4, 5, 6, 7]), ("44a", [4, 5]), ("48", [6, 7])]

/-- Het aantal leden van deze artikelen in de geldende tekst. -/
@[artikel "173"]
def aantalLeden : String → Nat
  | "44" => 7
  | "44a" => 2
  | "44k" => 5
  | "48" => 7
  | _ => 0

/-- Art. 173: geldt de uitzondering voor deze persoon? -/
@[artikel "173"]
def art173_geldt (zatInHetAmbt zonderOnderbreking zelfdeWaterschap : Bool) : Bool := zatInHetAmbt && zonderOnderbreking && zelfdeWaterschap

/-- **Art. 173 noemt leden van art. 44a die niet meer bestaan.** De regels over nevenfuncties stonden vroeger in art. 44a; sinds 2020 staan zij in art. 44k, en art. 44a gaat nu over beslag en heeft twee leden. -/
@[verkeerdeVerwijzing in "173", staat "44a" lid 4 en "44a" lid 5, bedoeld "44k"]
theorem art173_ledenBestaanNiet (a b c : Bool) : (art173_uitgezonderd.filter fun (x, l) => l.any (aantalLeden x < ·)) = [("44a", [4, 5])] ∧ [4, 5].all (· ≤ aantalLeden "44k") = true ∧ art173_geldt a b c = (a && b && c) := ⟨by decide, by decide, rfl⟩

end Wetgeving.Waterschapswet
