import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Verdachte

/-!
# Wetboek van Strafvordering, Boek 1, titel IV, eerste afdeling: aanhouding en inverzekeringstelling (art. 52–62a)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Tijdstippen en duren staan hier in minuten, gerekend vanaf een middernacht. Art. 136 stelt een dag op vierentwintig uur.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Zoveel uur in minuten. -/
def uur (n : Nat) : Nat := 60 * n

/-- Zoveel dagen van vierentwintig uur in minuten. -/
@[artikel "136" 1]
def etmaal (n : Nat) : Nat := uur (art136_dagInUren n)

/-! ## Art. 52–54: staande houden en aanhouden -/

/-- Art. 52: elke opsporingsambtenaar mag de verdachte staande houden en naar zijn personalia vragen. Een identiteitsbewijs
vorderen valt daar niet onder: art. 52 noemt alleen de eerste volzin van art. 27a lid 1. -/
@[artikel "52"]
def art52_handelingen : List Identiteitshandeling := [.vragen]

/-- Wie iemand wil aanhouden (art. 53 en 54). -/
@[artikel "53", artikel "54"]
inductive Aanhouder where
  | burger
  | opsporingsambtenaar
  | hulpofficier
  | officier
  /-- Art. 54 lid 5: vreemde ambtenaar; `verdrag`: een verdrag voorziet erin. -/
  | vreemdeAmbtenaar (verdrag : Bool)
  deriving DecidableEq, Repr

/-- De omstandigheden van een aanhouding. -/
structure Aanhoudingssituatie where
  /-- Art. 128: ontdekking op heterdaad. -/
  heterdaad : Bool
  feit : Feit
  /-- Art. 54 lid 1 en 2: bevel van de officier, mondeling (later in het proces-verbaal) of schriftelijk. -/
  bevelOfficier : Bool := false
  bevelHulpofficier : Bool := false
  /-- Art. 54 lid 3: het bevel van de officier kan niet worden afgewacht. -/
  officierNietAfTeWachten : Bool := false
  /-- Art. 54 lid 4: ook dat van de hulpofficier niet. -/
  hulpofficierNietAfTeWachten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 53 lid 1 en 54: is deze persoon bevoegd de verdachte aan te houden? Op heterdaad iedereen, voor elk strafbaar feit.
Daarbuiten alleen bij een misdrijf met voorlopige hechtenis. -/
@[artikel "53" 1, artikel "54" 1, artikel "54" 2, artikel "54" 3, artikel "54" 4, artikel "54" 5]
def Aanhouder.bevoegd (s : Aanhoudingssituatie) (a : Aanhouder) : Bool :=
  s.heterdaad || (s.feit.voorlopigeHechtenis && match a with
    | .burger => false
    | .officier => true
    | .hulpofficier => s.bevelOfficier || s.officierNietAfTeWachten
    | .opsporingsambtenaar =>
        s.bevelOfficier || (s.officierNietAfTeWachten && (s.bevelHulpofficier || s.hulpofficierNietAfTeWachten))
    | .vreemdeAmbtenaar verdrag => verdrag)

/-- **Voor een licht feit kan niemand buiten heterdaad worden aangehouden**, ook niet met een bevel van de officier. -/
theorem art54_lichtFeit (s : Aanhoudingssituatie) (a : Aanhouder) (h : s.heterdaad = false)
    (l : s.feit.voorlopigeHechtenis = false) : a.bevoegd s = false := by simp [Aanhouder.bevoegd, h, l]

/-- Lezing van art. 54 lid 4: een opsporingsambtenaar mag zonder bevel aanhouden als noch het bevel van de officier noch dat van
de hulpofficier kan worden afgewacht. Lid 4 zegt "of"; naar de letter zou één van beide genoeg zijn, maar dan verliest lid 3 zijn
zin, dat de hulpofficier in de plaats van de officier stelt. -/
theorem art54_lid4_beide (f : Feit) :
    Aanhouder.opsporingsambtenaar.bevoegd { heterdaad := false, feit := f, officierNietAfTeWachten := true } = false := by
  simp [Aanhouder.bevoegd]

/-- Wat er na de aanhouding onverwijld moet gebeuren (art. 53 lid 2 en 3 en 54). -/
@[artikel "53" 2, artikel "53" 3]
inductive NaAanhouding where
  /-- Een burger levert de verdachte en diens voorwerpen aan een opsporingsambtenaar over. -/
  | overleverenAanOpsporingsambtenaar
  /-- Ten spoedigste naar de plaats van verhoor, voor (hulp)officier. -/
  | voorgeleiden
  deriving DecidableEq, Repr

@[artikel "53" 2, artikel "53" 3, artikel "54" 5]
def Aanhouder.daarna : Aanhouder → NaAanhouding
  | .burger => .overleverenAanOpsporingsambtenaar
  | _ => .voorgeleiden

/-! ## Art. 55 en 55a: plaatsen betreden en doorzoeken -/

/-- De plaats die voor de aanhouding wordt betreden. -/
inductive Plaats where
  /-- `toestemming`: de bewoner stemt in. -/
  | woning (toestemming : Bool)
  /-- Een ruimte die niet als woning dient. Art. 12 Algemene wet op het binnentreden noemt vergaderzalen van
  vertegenwoordigende organen, ruimten voor een godsdienstoefening en zittingszalen. -/
  | ruimte (r : AlgemeneWetOpHetBinnentreden.Art12_Ruimte)
  deriving DecidableEq, Repr

/-- Art. 55: mag deze persoon de plaats betreden om aan te houden? Een burger alleen bij een misdrijf op heterdaad, en niet
zomaar een woning. Voor een woning zonder toestemming heeft de opsporingsambtenaar ook een machtiging op grond van de Algemene
wet op het binnentreden nodig. -/
@[artikel "55" 1, artikel "55" 2]
def art55_betreden (burger heterdaad misdrijf : Bool) : Plaats → Bool
  | .woning toestemming => if burger then heterdaad && misdrijf && toestemming else true
  | .ruimte r => if burger then heterdaad && misdrijf && r == .overig else true

/-- **Een burger mag niemand uit een kerk halen**, ook niet als er geen dienst is: art. 55 lid 1 verwijst naar de plaatsen van
art. 12, niet naar het gebruik ervan. -/
theorem art55_kerk (h m : Bool) : art55_betreden true h m (.ruimte .godsdienstoefening) = false := by
  cases h <;> cases m <;> rfl

/-- Art. 55a lid 1: mag een plaats worden doorzocht om de verdachte aan te houden? Op heterdaad of bij een misdrijf met voorlopige
hechtenis, met machtiging van de officier, behalve bij dringende noodzaak. -/
@[artikel "55a" 1]
def art55a_doorzoeken (heterdaad : Bool) (f : Feit) (machtigingOfficier dringendNoodzakelijk : Bool) : Bool :=
  (heterdaad || f.voorlopigeHechtenis) && (machtigingOfficier || dringendNoodzakelijk)

/-- Art. 55a lid 2: is het binnentreden in een woning zonder toestemming gedekt? Machtigde de officier de doorzoeking, dan is geen
machtiging op grond van art. 2 Algemene wet op het binnentreden meer nodig. -/
@[artikel "55a" 2]
def art55a_binnentreden (machtigingOfficier : Bool) (b : AlgemeneWetOpHetBinnentreden.Binnentreding) : Bool :=
  machtigingOfficier || AlgemeneWetOpHetBinnentreden.art2_machtigingInOrde b

/-! ## Art. 55b–56: onderzoek aan de verdachte -/

/-- Art. 55b: fouilleren om de identiteit vast te stellen: bij een staande gehouden of aangehouden verdachte, voor zover nodig. In
het openbaar alleen als anders het bewijs van zijn identiteit verdwijnt; daarvan komt een proces-verbaal (lid 3). -/
@[artikel "55b" 1, artikel "55b" 2, artikel "55b" 3]
def art55b_identiteitsfouillering (staandeOfAangehouden noodzakelijk inOpenbaar dreigendeWegmaking : Bool) : Bool :=
  staandeOfAangehouden && noodzakelijk && (!inOpenbaar || dreigendeWegmaking)

/-- Art. 55c lid 1–3: welke handelingen dienen om de identiteit van de verdachte vast te stellen? Bij een misdrijf met voorlopige
hechtenis altijd foto's en vingerafdrukken, ook als hij niet is aangehouden maar wordt verhoord; bij een ander feit alleen bij
twijfel en op bevel van de (hulp)officier. -/
@[artikel "55c" 1, artikel "55c" 2, artikel "55c" 3]
def VerdachteInVerhoor.identificatie (v : VerdachteInVerhoor) (verhoord twijfel bevel : Bool) : List Identiteitshandeling :=
  if (v.aangehouden || verhoord) && v.feit.voorlopigeHechtenis then art27a_lid1_vaststellen true
  else if twijfel && bevel then art27a_lid1_vaststellen true
  else if v.aangehouden then art27a_lid1_vaststellen false else []

/-- Art. 55c lid 4 en 5: waarvoor foto's en vingerafdrukken verder mogen worden gebruikt. -/
@[artikel "55c" 4, artikel "55c" 5]
inductive GebruikAfdrukken where
  | vaststellenIdentiteit | voorkomenOpsporenVervolgenBerechten | identificatieLijk | anders
  deriving DecidableEq, Repr

@[artikel "55c" 4]
def GebruikAfdrukken.toegestaan (g : GebruikAfdrukken) : Bool := g != .anders

/-- Een onderzoek naar gebruik van alcohol of andere middelen na geweld (art. 55d en 55e). -/
@[artikel "55d", artikel "55e"]
structure Middelenonderzoek where
  aangehouden : Bool
  /-- Geweldsmisdrijf met voorlopige hechtenis dat bij algemene maatregel van bestuur is aangewezen, of dood of letsel door schuld
  (art. 307 lid 1 en 308 lid 1 en 2 Sr). -/
  aangewezenMisdrijf : Bool
  /-- Aanwijzingen dat hij onder invloed was. -/
  aanwijzingen : Bool
  /-- Ademonderzoek is om bijzondere geneeskundige redenen onwenselijk. -/
  ademOnwenselijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 55d lid 1–4: mag een opsporingsambtenaar (art. 141 onder a–c) het voorlopig onderzoek bevelen? -/
@[artikel "55d" 1, artikel "55d" 2, artikel "55d" 3, artikel "55d" 4]
def Middelenonderzoek.voorlopig (m : Middelenonderzoek) (ademonderzoek : Bool) : Bool :=
  m.aangehouden && m.aangewezenMisdrijf && m.aanwijzingen && !(ademonderzoek && m.ademOnwenselijk)

/-- Wat het voorlopig onderzoek opleverde (art. 55e). -/
inductive Middelenvermoeden where
  | geen
  /-- Alcohol boven de grenswaarde. -/
  | alcohol
  /-- Andere middelen, al dan niet met alcohol. -/
  | andereMiddelen
  deriving DecidableEq, Repr

/-- Art. 55e lid 1–3: mag bloedonderzoek worden bevolen? Bij alcohol alleen als het nader ademonderzoek onwenselijk is of niet
werd voltooid; bij andere middelen meteen. Het bevel geeft de officier, en alleen als hij niet kan worden afgewacht de
hulpofficier. Een arts of verpleegkundige neemt niet meer bloed af dan nodig (lid 4). -/
@[artikel "55e" 1, artikel "55e" 2, artikel "55e" 3, artikel "55e" 4, artikel "55e" 5]
def art55e_bloedonderzoek (v : Middelenvermoeden) (ademOnwenselijkOfOnvoltooid officier officierNietAfTeWachten : Bool) : Bool :=
  (match v with
    | .geen => false
    | .alcohol => ademOnwenselijkOfOnvoltooid
    | .andereMiddelen => true) && (officier || officierNietAfTeWachten)

/-- Onderzoek aan of in het lichaam (art. 56). -/
@[artikel "56"]
inductive Lichaamsonderzoek where
  | kleding
  | aanLichaam
  /-- Lid 2: schouwen, röntgen, echografie of inwendig onderzoek, door een arts. -/
  | inLichaam (doorArts geneeskundigOnwenselijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 56: wie het onderzoek mag bepalen. Altijd zijn ernstige bezwaren nodig; onderzoek aan of in het lichaam vergt ook het
belang van het onderzoek en een besloten plaats (lid 3, "voor zover mogelijk" door iemand van hetzelfde geslacht). -/
@[artikel "56" 1, artikel "56" 2, artikel "56" 3, artikel "56" 4]
def Lichaamsonderzoek.bevoegd (o : Lichaamsonderzoek) (wie : Aanhouder) (ernstigeBezwaren belangOnderzoek beslotenPlaats : Bool) :
    Bool :=
  ernstigeBezwaren && match o with
    | .kleding => wie != .burger
    | .aanLichaam => (wie == .officier || wie == .hulpofficier) && belangOnderzoek && beslotenPlaats
    | .inLichaam arts onwenselijk => wie == .officier && belangOnderzoek && beslotenPlaats && arts && !onwenselijk

/-! ## Art. 56a en 56b: ophouden voor onderzoek -/

/-- Art. 56a lid 2: het maximum in uren. -/
@[artikel "56a" 2]
def art56a_uren (f : Feit) : Nat := if f.voorlopigeHechtenis then 9 else 6

/-- Art. 56b lid 1: de verlenging, eenmaal zes uur, alleen om de identificatie af te ronden bij een feit zonder voorlopige
hechtenis. Het bevel is schriftelijk, omschrijft feit en verdenking en gaat in afschrift naar de verdachte (lid 2 en 3). -/
@[artikel "56b" 1, artikel "56b" 2, artikel "56b" 3]
def art56b_extraUren (f : Feit) (identificatieNietAfgerond bevelInOrde : Bool) : Nat :=
  if !f.voorlopigeHechtenis && identificatieNietAfgerond && bevelInOrde then 6 else 0

/-- Art. 56a lid 2: het tijdstip waarop een ophouding van `duur` minuten die op `start` begint, uiterlijk eindigt. De tijd tussen
middernacht en negen uur 's morgens telt niet mee. -/
@[artikel "56a" 2]
def art56a_einde (start duur : Nat) : Nat :=
  let m := start % 1440
  let dag := start - m
  let begin_ := max m 540
  if duur ≤ 1440 - begin_ then dag + begin_ + duur else dag + 1440 + 540 + (duur - (1440 - begin_))

/-- **Door de nachturen duurt het ophouden op de klok hoogstens negen uur langer.** -/
theorem art56a_nachttijd (start duur : Nat) (h : duur ≤ 900) :
    start + duur ≤ art56a_einde start duur ∧ art56a_einde start duur ≤ start + duur + 540 := by
  unfold art56a_einde
  have hm : start % 1440 < 1440 := Nat.mod_lt _ (by decide)
  have hs : start % 1440 ≤ start := Nat.mod_le _ _
  generalize start % 1440 = m at *
  simp only
  by_cases hd : m ≤ 540
  · rw [Nat.max_eq_right hd]; split <;> omega
  · rw [Nat.max_eq_left (by omega)]; split <;> omega

/-- Aangehouden om 10:00: vrij of in verzekering om 19:00. Aangehouden om 20:00: om 14:00 de volgende dag, achttien uur later. -/
example : art56a_einde (uur 10) (uur 9) = uur 19 ∧ art56a_einde (uur 20) (uur 9) = etmaal 1 + uur 14 := by decide

/-- Art. 56a lid 1, 4 en 5: wat na de voorgeleiding kan. -/
@[artikel "56a" 1, artikel "56a" 3, artikel "56a" 4, artikel "56a" 5]
inductive NaVoorgeleiding where
  | ophoudenVoorOnderzoek
  | inVrijheid
  /-- Alleen de hulpofficier: onverwijld naar de officier. -/
  | doorgeleidenNaarOfficier
  | inverzekeringstelling
  /-- Art. 60: onverwijld naar de rechter-commissaris, omdat de officier bewaring nodig acht. -/
  | naarRechterCommissaris
  deriving DecidableEq, Repr

/-- Art. 56a lid 1, 57 en 60: welke beslissingen openstaan. Ophouden kan bij elk feit in het belang van het onderzoek, een
inverzekeringstelling alleen bij voorlopige hechtenis (art. 58 lid 1). -/
@[artikel "56a" 1, artikel "56a" 3, artikel "58" 1, artikel "60", artikel "53" 4]
def NaVoorgeleiding.mogelijk (b : NaVoorgeleiding) (f : Feit) (doorOfficier belangOnderzoek : Bool) : Bool :=
  match b with
  | .inVrijheid => true
  | .ophoudenVoorOnderzoek => belangOnderzoek
  | .inverzekeringstelling => belangOnderzoek && f.voorlopigeHechtenis
  | .doorgeleidenNaarOfficier => !doorOfficier
  | .naarRechterCommissaris => doorOfficier && f.voorlopigeHechtenis

/-! ## Art. 57–59c: inverzekeringstelling -/

/-- Een inverzekeringstelling (art. 57–59). -/
@[artikel "57", artikel "58", artikel "59"]
structure Inverzekeringstelling where
  feit : Feit
  /-- Art. 57 lid 1: gegeven door de (hulp)officier voor wie hij is geleid of die hem zelf aanhield. -/
  bevoegdGegeven : Bool
  /-- Art. 57 lid 1 en 2: de verdachte is eerst verhoord, met gelegenheid voor zijn raadsman. -/
  vooraf_verhoord : Bool
  /-- Art. 57 lid 1: in het belang van het onderzoek, waaronder het uitreiken van mededelingen in persoon. -/
  belangOnderzoek : Bool
  /-- Art. 59 lid 1–4: gedagtekend, ondertekend, met feit, grond, omstandigheden en verdachte; afschrift uitgereikt. -/
  bevelInOrde : Bool
  /-- Het tijdstip waarop zij ingaat. -/
  ingang : Nat
  /-- Art. 58 lid 2: de duur van het bevel in minuten. -/
  duur : Nat
  /-- Art. 58 lid 2: de eenmalige verlenging door de officier, in minuten, bij dringende noodzaak. -/
  verlenging : Nat := 0
  dringendNoodzakelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 57–59: is de inverzekeringstelling rechtmatig? -/
@[artikel "57" 1, artikel "57" 2, artikel "57" 3, artikel "58" 1, artikel "58" 2, artikel "59" 1, artikel "59" 2,
  artikel "59" 3, artikel "59" 4]
def Inverzekeringstelling.rechtmatig (i : Inverzekeringstelling) : Bool :=
  i.feit.voorlopigeHechtenis && i.bevoegdGegeven && i.vooraf_verhoord && i.belangOnderzoek && i.bevelInOrde &&
    decide (i.duur ≤ etmaal 3) && (i.verlenging == 0 || (i.dringendNoodzakelijk && decide (i.verlenging ≤ etmaal 3)))

/-- Het tijdstip waarop zij uiterlijk eindigt. -/
@[artikel "58" 2]
def Inverzekeringstelling.einde (i : Inverzekeringstelling) : Nat := i.ingang + i.duur + i.verlenging

/-- Met verlenging duurt een rechtmatige inverzekeringstelling hoogstens zes dagen. -/
theorem Inverzekeringstelling.hoogstensZesDagen (i : Inverzekeringstelling) (h : i.rechtmatig = true) :
    i.duur + i.verlenging ≤ etmaal 6 := by
  simp only [Inverzekeringstelling.rechtmatig, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have h1 : i.duur ≤ 4320 := h.1.2
  have h2 : i.verlenging ≤ 4320 := by
    rcases h.2 with e | e
    · omega
    · exact e.2
  show i.duur + i.verlenging ≤ 8640
  omega

/-- Aan wie of wat een bevel tot inverzekeringstelling verder raakt (art. 57 lid 4 en 59 lid 5–7). -/
@[artikel "57" 4, artikel "59" 5, artikel "59" 6, artikel "59" 7]
inductive Vervolgplicht where
  /-- Art. 57 lid 4: onverwijld, als de hulpofficier het bevel gaf. -/
  | officierInlichten
  /-- Art. 59 lid 5. -/
  | reclasseringInlichten
  /-- Art. 59 lid 7: schriftelijk, zo spoedig mogelijk. -/
  | vertalen
  deriving DecidableEq, Repr

@[artikel "57" 4, artikel "59" 5, artikel "59" 7]
def vervolgplichten (doorHulpofficier tolkNodig : Bool) : List Vervolgplicht :=
  [.reclasseringInlichten] ++ (if doorHulpofficier then [.officierInlichten] else []) ++ if tolkNodig then [.vertalen] else []

/-- Art. 59 lid 6: de plaats: een politiebureau, of in bijzondere gevallen op last van de officier een huis van bewaring. -/
@[artikel "59" 6]
def art59_plaatsToegestaan (politiebureau bijzonderGeval lastOfficier : Bool) : Bool :=
  politiebureau || (bijzonderGeval && lastOfficier)

/-- Art. 57 lid 5 en 58 lid 3: moet de verdachte nu vrij? Zodra het onderzoek het toelaat; is alleen nog een mededeling uit te
reiken, dan daarna. -/
@[artikel "57" 5, artikel "58" 3]
def art57_lid5_vrijlaten (onderzoekVergtHechtenis alleenUitreiking uitgereikt : Bool) : Bool :=
  if alleenUitreiking then uitgereikt else !onderzoekVergtHechtenis

/-- **Koppelpunt art. 15 Grondwet.** Art. 59a lid 1: uiterlijk drie dagen en achttien uur na de aanhouding staat de verdachte voor
de rechter-commissaris. In minuten. -/
@[artikel "59a" 1]
def art59a_termijn : Nat := etmaal 3 + uur 18

/-- Art. 59a lid 1 en 59b: is de voorgeleiding op tijd? Wie door de (hulp)officier is vrijgelaten, hoeft niet meer te komen. -/
@[artikel "59a" 1, artikel "59b"]
def art59a_opTijd (aanhouding : Nat) (voorgeleid vrijgelaten : Option Nat) : Bool :=
  voorgeleid.any (fun t => decide (t ≤ aanhouding + art59a_termijn)) ||
    vrijgelaten.any fun t => decide (t ≤ aanhouding + art59a_termijn)

/-- **De achttien uur van art. 59a is het langst mogelijke ophouden.** Wie volgens de regels is opgehouden en daarna drie dagen in
verzekering zit, zit nooit langer dan drie dagen en achttien uur vast. De termijn past precies: een verlenging van de
inverzekeringstelling kan dus alleen nadat de rechter-commissaris de verdachte heeft gezien. -/
theorem art59a_passendOpOphouden (aanhouding : Nat) :
    art56a_einde aanhouding (uur 9) + etmaal 3 ≤ aanhouding + art59a_termijn := by
  have h := (art56a_nachttijd aanhouding (uur 9) (by decide)).2
  have e1 : uur 9 = 540 := rfl
  have e2 : etmaal 3 = 4320 := rfl
  have e3 : art59a_termijn = 5400 := rfl
  omega

/-- Aangehouden om 20:00 is er geen minuut speling. -/
example : art56a_einde (uur 20) (uur 9) + etmaal 3 = uur 20 + art59a_termijn := by decide

/-- Wat de rechter-commissaris beslist (art. 59a lid 5). -/
@[artikel "59a" 5]
inductive Toetsingsbeslissing where
  | onmiddellijkVrij
  | verzoekAfgewezen
  | aantekening
  deriving DecidableEq, Repr

/-- Art. 59a lid 2–6: de beslissing na het verhoor. Raadsman en officier kunnen erbij zijn; de beschikking is gemotiveerd en gaat
onverwijld naar officier en verdachte. -/
@[artikel "59a" 2, artikel "59a" 3, artikel "59a" 4, artikel "59a" 5, artikel "59a" 6]
def Inverzekeringstelling.toets (i : Inverzekeringstelling) (verzoekVrijlating : Bool) : Toetsingsbeslissing :=
  if !i.rechtmatig then .onmiddellijkVrij else if verzoekVrijlating then .verzoekAfgewezen else .aantekening

/-- Art. 59c lid 1: hoger beroep. Alleen de officier, veertien dagen na de beschikking tot vrijlating; de verdachte heeft tegen een
afwijzing geen rechtsmiddel. -/
@[artikel "59c" 1, artikel "59c" 2, artikel "59c" 3]
def Toetsingsbeslissing.hogerBeroepTot (t : Toetsingsbeslissing) (beschikking : Dag) (officier : Bool) : Option Dag :=
  if officier && t == .onmiddellijkVrij then some (uitersteDag beschikking 14) else none

/-- De verdachte kan nooit in beroep tegen het oordeel dat zijn inverzekeringstelling rechtmatig is. -/
theorem art59c_verdachteZonderBeroep (t : Toetsingsbeslissing) (d : Dag) : t.hogerBeroepTot d false = none := rfl

/-! ## Art. 61a–62a: maatregelen in het belang van het onderzoek -/

/-- Een maatregel in het belang van het onderzoek (art. 61a lid 1 en 62 lid 2). De opsomming is niet uitputtend ("onder meer"). -/
@[artikel "61a" 1, artikel "62" 2]
inductive Onderzoeksmaatregel where
  /-- a -/ | fotosEnVideo
  /-- b -/ | matenEnAfdrukken
  /-- c -/ | confrontatie
  /-- d -/ | geurproef
  /-- e -/ | haar
  /-- f -/ | kledingOfAttributen
  /-- g -/ | observatiecel
  /-- h -/ | schotresten
  /-- Art. 62 lid 2 onder a: beperkingen in bezoek, telefoon, post en media. -/
  | beperkingen
  /-- Art. 62 lid 2 onder b. -/
  | ziekenhuisOfMedischToezicht
  deriving DecidableEq, Repr

/-- Art. 61a, 62 en 76: in welke fase kan de maatregel worden bevolen? Bij het ophouden alleen onder a–h en alleen bij verdenking
van een misdrijf met voorlopige hechtenis. -/
@[artikel "61a" 1, artikel "61a" 2, artikel "61a" 3, artikel "62" 1, artikel "62" 2, artikel "62" 3, artikel "76"]
def Onderzoeksmaatregel.mogelijk (m : Onderzoeksmaatregel) (fase : Vrijheidsbeneming) (f : Feit) : Bool :=
  f.voorlopigeHechtenis && match fase with
    | .ophoudenVoorOnderzoek => m != .beperkingen && m != .ziekenhuisOfMedischToezicht
    | .inverzekeringstelling | .bewaring | .gevangenneming | .gevangenhouding => true
    | _ => false

/-- Art. 62a lid 1 en 2: mag de hulpofficier de maatregel bevelen? Alleen in de politiefase, als de officier niet kan worden
afgewacht, en nooit het afscheren of laten groeien van haar. -/
@[artikel "62a" 1, artikel "62a" 2, artikel "62a" 3]
def Onderzoeksmaatregel.doorHulpofficier (m : Onderzoeksmaatregel) (fase : Vrijheidsbeneming) (officierNietAfTeWachten : Bool) :
    Bool :=
  (fase == .ophoudenVoorOnderzoek || fase == .inverzekeringstelling) && officierNietAfTeWachten && m != .haar

/-- Art. 62 lid 5 en 62a lid 4: staat er bezwaar open, en schorst dat? Alleen tegen beperkingen; uitvoering in afwachting van de
rechter alleen als dat volstrekt noodzakelijk is. -/
@[artikel "62" 5, artikel "62a" 4]
def Onderzoeksmaatregel.bezwaar (m : Onderzoeksmaatregel) (volstrektNoodzakelijk : Bool) : Bool × Bool :=
  (m == .beperkingen, m == .beperkingen && !volstrektNoodzakelijk)

/-- **Tegen plaatsing in een observatiecel staat geen bezwaar open, tegen het inhouden van de krant wel.** -/
theorem art62a_bezwaarAlleenBeperkingen : (Onderzoeksmaatregel.observatiecel.bezwaar false).1 = false ∧
    (Onderzoeksmaatregel.beperkingen.bezwaar false).1 = true := by decide

/-- Art. 62 lid 4: vóór een vordering tot bewaring leest de officier het rapport van de reclassering, als dat er is. -/
@[artikel "62" 4]
def art62_lid4_magVorderen (rapport gelezen : Bool) : Bool := !rapport || gelezen

end Wetgeving.WetboekVanStrafvordering
