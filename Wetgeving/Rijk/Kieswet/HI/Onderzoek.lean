import Wetgeving.Rijk.Kieswet.HH.Kandidatenlijst
import Wetgeving.Rijk.Kieswet.HP.Kandidaten

/-!
# Kieswet, hoofdstuk I en S: onderzoek, geldigheid en nummering van de kandidatenlijsten

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Met art. Pa 13, Pa 17, Y 13–Y 17 en Y 35–Y 35c, en Ya 10a en
Ya 16. De termijnen staan in `HC/Termijnen.lean`.

De wet schrapt "in de volgorde in dit lid aangewezen". Die volgorde telt: wie eerder is geschrapt, telt niet mee voor het
hoogste aantal kandidaten (onder i), dus de namen erachter schuiven op.
-/

namespace Wetgeving.Kieswet

/-! ## Art. I 6 lid 1 en S 4 lid 1: het schrappen van kandidaten -/

/-- Wat over een kandidaat op een lijst moet vaststaan. -/
structure KandidaatOpLijst where
  persoon : Nat
  /-- Art. H 8: vermeld zoals voorgeschreven. -/
  juistVermeld : Bool := true
  /-- Art. H 9: de instemming, na `art_H9_instemming`. -/
  instemming : Bool := true
  /-- De woonplaats ligt buiten het Europese deel van Nederland; bij de eilandsraad en het kiescollege daar: buiten het
  openbaar lichaam (art. Ya 16 en Ya 28). -/
  woontBuiten : Bool := false
  gemachtigde : Bool := false
  /-- Art. Pa 13: kiest ervoor geen gemachtigde aan te wijzen en ontvangt berichten elektronisch. -/
  elektronischeKennisgeving : Bool := false
  /-- Art. H 7 lid 1: bereikt tijdens de zittingsperiode de vereiste leeftijd. -/
  leeftijdInZittingsperiode : Bool := true
  /-- Ingezetene van het gebied van het orgaan; bij het kiescollege voor niet-ingezetenen: van Nederland. -/
  ingezetene : Bool := true
  /-- Art. H 7 lid 3 en Pa 12: verklaart zich bij benoeming te vestigen waar dat nodig is. -/
  vestigingsverklaring : Bool := false
  /-- Zo'n verklaring is ook elders afgelegd voor een ander orgaan van dezelfde soort. -/
  vestigingOokElders : Bool := false
  /-- Art. H 7 lid 2: staat op meer lijsten voor dezelfde kieskring. -/
  opMeerLijsten : Bool := false
  overleden : Bool := false
  /-- Art. Y 13: verklaart niet in een andere lidstaat kandidaat te zijn. -/
  verklaringY13 : Bool := true
  /-- Art. Y 35: onderdaan van een andere lidstaat zonder Nederlandse nationaliteit. -/
  alleenAndereLidstaat : Bool := false
  /-- Art. Y 35 lid 1: verklaart daar niet te zijn uitgesloten. -/
  verklaringY35 : Bool := false
  /-- Art. Y 35c lid 1: die lidstaat meldde voor de zitting dat hij is uitgesloten. -/
  uitgeslotenVolgensLidstaat : Bool := false
  deriving DecidableEq, Repr

/-- De gronden om een kandidaat te schrappen. De letters zijn die van art. I 6 lid 1. -/
@[artikel "I 6" 1, artikel "S 4" 1, artikel "Y 17", artikel "Y 35a", artikel "Y 35c" 1]
inductive Schrapgrond where
  | y17_andereLidstaat
  | a_vermelding | b_instemming | c_gemachtigde | d_leeftijd | e_geenIngezetene | f_vestigingElders | g_meerLijsten
  | h_overleden | i_teVeel
  | y35a_verklaring | y35c_uitgesloten
  deriving DecidableEq, Repr

/-- Art. I 6 lid 1, S 4 lid 1, Pa 13, Pa 17, Y 17, Y 35a en Y 35c: geldt deze grond voor deze kandidaat? Grond i hangt van de
plaats op de lijst af en volgt in `art_I6_onderzoek`. -/
@[artikel "I 6" 1, artikel "S 4" 1, artikel "Pa 13", artikel "Pa 17", artikel "Y 17", artikel "Y 35a", artikel "Ya 16"]
def art_I6_vanToepassing (orgaan : Vertegenwoordiging) (k : KandidaatOpLijst) : Schrapgrond → Bool
  | .y17_andereLidstaat => orgaan == .europeesParlement && !k.verklaringY13
  | .a_vermelding => !k.juistVermeld
  | .b_instemming => !k.instemming
  | .c_gemachtigde => k.woontBuiten && !k.gemachtigde &&
      !(orgaan == .kiescollegeNietIngezetenen && k.elektronischeKennisgeving)
  | .d_leeftijd => !k.leeftijdInZittingsperiode
  | .e_geenIngezetene => (match orgaan with
      | .kiescollegeNietIngezetenen => k.ingezetene
      | .provincialeStaten | .algemeenBestuur | .gemeenteraad | .eilandsraad | .kiescollegeCaribisch => !k.ingezetene
      | _ => false) && !k.vestigingsverklaring
  | .f_vestigingElders => (match orgaan with
      | .provincialeStaten | .algemeenBestuur | .gemeenteraad | .eilandsraad | .kiescollegeCaribisch => true
      | _ => false) && k.vestigingsverklaring && k.vestigingOokElders
  | .g_meerLijsten => k.opMeerLijsten
  | .h_overleden => k.overleden
  | .i_teVeel => false
  | .y35a_verklaring => orgaan == .europeesParlement && k.alleenAndereLidstaat && !k.verklaringY35
  | .y35c_uitgesloten => orgaan == .europeesParlement && k.alleenAndereLidstaat && k.uitgeslotenVolgensLidstaat

/-- De volgorde van art. I 6 lid 1. Art. Y 17 zet zijn grond "in de eerste plaats"; art. Y 35a en Y 35c noemen geen plaats
en staan hier achteraan, voor het maximum. -/
@[artikel "I 6" 1, artikel "Y 17"]
def art_I6_volgorde : List Schrapgrond := [.y17_andereLidstaat, .a_vermelding, .b_instemming, .c_gemachtigde,
  .d_leeftijd, .e_geenIngezetene, .f_vestigingElders, .g_meerLijsten, .h_overleden, .y35a_verklaring,
  .y35c_uitgesloten]

/-- De grond waarop een kandidaat wordt geschrapt, los van zijn plaats: de eerste in de volgorde. -/
@[artikel "I 6" 1]
def art_I6_grond (orgaan : Vertegenwoordiging) (k : KandidaatOpLijst) : Option Schrapgrond :=
  art_I6_volgorde.find? (art_I6_vanToepassing orgaan k)

/-- De uitkomst voor een lijst: wie blijft, en wie op welke grond is geschrapt. -/
structure Onderzoeksuitkomst where
  blijft : List Nat
  geschrapt : List (Nat × Schrapgrond)
  deriving DecidableEq, Repr

/-- Art. I 6 lid 1 en S 4 lid 1: schrap eerst op de gronden per persoon, daarna wie boven het maximum van art. H 6 staat. -/
@[artikel "I 6" 1, artikel "S 4" 1]
def art_I6_onderzoek (orgaan : Vertegenwoordiging) (maximum : Nat) (lijst : List KandidaatOpLijst) :
    Onderzoeksuitkomst :=
  let over := (lijst.filter fun k => (art_I6_grond orgaan k).isNone).map (·.persoon)
  { blijft := over.take maximum
    geschrapt := (lijst.filterMap fun k => (art_I6_grond orgaan k).map (k.persoon, ·)) ++
      (over.drop maximum).map (·, .i_teVeel) }

/-- Na het onderzoek staan er nooit te veel namen op de lijst. -/
theorem art_I6_hoogstens (orgaan : Vertegenwoordiging) (m : Nat) (l : List KandidaatOpLijst) :
    (art_I6_onderzoek orgaan m l).blijft.length ≤ m := by
  simp [art_I6_onderzoek, List.length_take]; omega

/-- Elke kandidaat blijft of wordt geschrapt, en nooit allebei: de aantallen tellen op. -/
theorem art_I6_volledig (orgaan : Vertegenwoordiging) (m : Nat) (l : List KandidaatOpLijst) :
    (art_I6_onderzoek orgaan m l).blijft.length + (art_I6_onderzoek orgaan m l).geschrapt.length = l.length := by
  have h : ∀ l : List KandidaatOpLijst, (l.filter fun k => (art_I6_grond orgaan k).isNone).length +
      (l.filterMap fun k => (art_I6_grond orgaan k).map (k.persoon, ·)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons k r ih => cases hk : art_I6_grond orgaan k <;> simp [hk] <;> omega
  have := h l
  simp only [art_I6_onderzoek, List.length_take, List.length_append, List.length_map, List.length_drop]
  omega

/-! ## Art. I 5 en S 3: de geldigheid van de lijst -/

/-- Wat over een ingeleverde lijst moet vaststaan. -/
structure IngeleverdeLijst where
  /-- Onder a: op de dag en binnen de uren van art. H 1, bij het bureau of een gezaghebber (art. Ya 10a). -/
  opTijd : Bool := true
  /-- Onder b: het bewijs van betaling is bijgevoegd. -/
  betalingsbewijs : Bool := true
  /-- Onder c: genoeg ondersteuning, na `art_H4_voldoende`. -/
  ondersteuningVoldoende : Bool := true
  /-- Onder d: volgens het model. -/
  volgensModel : Bool := true
  /-- Onder e: persoonlijk ingeleverd door een bevoegde kiezer. -/
  doorBevoegdeKiezer : Bool := true
  /-- Onder f: de inleveraar heeft zich geïdentificeerd. -/
  geidentificeerd : Bool := true
  voorgeschiedenis : Voorgeschiedenis := .geen
  kandidaten : List KandidaatOpLijst
  deriving DecidableEq, Repr

@[artikel "I 5"]
inductive Ongeldigheidsgrond where
  | a_nietOpTijd | b_betaling | c_ondersteuning | d_model | e_onbevoegdeInleveraar | f_identificatie
  | g_geenKandidaten
  deriving DecidableEq, Repr

/-- Art. I 5 en S 3: de gronden waarop een lijst ongeldig is. Art. S 3 kent b, e en f niet: de Eerste Kamer heeft geen
waarborgsom, en de lijst mag door ieder worden overhandigd. -/
@[artikel "I 5", artikel "S 3", artikel "Ya 10a", artikel "Ya 31c"]
def art_I5_ongeldig (orgaan : Vertegenwoordiging) (l : IngeleverdeLijst) : List Ongeldigheidsgrond :=
  let waarborgsom := (art_H12_H14_waarborgsom orgaan).isSome && !art_H4_lid8_vrijgesteld l.voorgeschiedenis
  let ek := orgaan == .eersteKamer
  (if l.opTijd then [] else [.a_nietOpTijd]) ++
  (if waarborgsom && !l.betalingsbewijs then [.b_betaling] else []) ++
  (if l.ondersteuningVoldoende then [] else [.c_ondersteuning]) ++
  (if l.volgensModel then [] else [.d_model]) ++
  (if ek || l.doorBevoegdeKiezer then [] else [.e_onbevoegdeInleveraar]) ++
  (if ek || l.geidentificeerd then [] else [.f_identificatie]) ++
  (if (art_I6_onderzoek orgaan (art_H6_lid2_maximum l.voorgeschiedenis) l.kandidaten).blijft.isEmpty
    then [.g_geenKandidaten] else [])

/-! ## Art. I 2: herstelbare verzuimen -/

/-- Art. I 2 lid 1 (en S 1 lid 3, Y 15 en Y 35 lid 3): de verzuimen die de inleveraar mag herstellen. -/
@[artikel "I 2" 1, artikel "S 1" 3, artikel "Y 15", artikel "Y 35" 3]
inductive Verzuim where
  | a_ondersteuning | b_vestiging | c_vermelding | d_instemming | e_gemachtigde | f_betaling | g_inleveraar
  | h_identificatie | i_aanduiding
  | y15_andereLidstaat | y35_verklaring
  deriving DecidableEq, Repr

/-- Wat er gebeurt als een verzuim blijft bestaan. -/
inductive Gevolg where
  | lijstOngeldig (g : Ongeldigheidsgrond)
  | kandidaatGeschrapt (g : Schrapgrond)
  | aanduidingGeschrapt
  deriving DecidableEq, Repr

/-- Art. I 2 lid 1 naast art. I 5, I 6, Y 17 en Y 35a: het gevolg van een niet hersteld verzuim. -/
@[artikel "I 2" 1, artikel "I 5", artikel "I 6"]
def Verzuim.gevolg : Verzuim → Gevolg
  | .a_ondersteuning => .lijstOngeldig .c_ondersteuning
  | .b_vestiging => .kandidaatGeschrapt .e_geenIngezetene
  | .c_vermelding => .kandidaatGeschrapt .a_vermelding
  | .d_instemming => .kandidaatGeschrapt .b_instemming
  | .e_gemachtigde => .kandidaatGeschrapt .c_gemachtigde
  | .f_betaling => .lijstOngeldig .b_betaling
  | .g_inleveraar => .lijstOngeldig .e_onbevoegdeInleveraar
  | .h_identificatie => .lijstOngeldig .f_identificatie
  | .i_aanduiding => .aanduidingGeschrapt
  | .y15_andereLidstaat => .kandidaatGeschrapt .y17_andereLidstaat
  | .y35_verklaring => .kandidaatGeschrapt .y35a_verklaring

def Verzuim.alle : List Verzuim := [.a_ondersteuning, .b_vestiging, .c_vermelding, .d_instemming, .e_gemachtigde,
  .f_betaling, .g_inleveraar, .h_identificatie, .i_aanduiding, .y15_andereLidstaat, .y35_verklaring]

/-- Kan een gebrek met dit gevolg worden hersteld? -/
@[artikel "I 2" 1]
def Gevolg.herstelbaar (g : Gevolg) : Bool := Verzuim.alle.any (·.gevolg == g)

/-- Niet herstelbaar zijn: te laat inleveren, een verkeerd model en een lege lijst. -/
theorem art_I2_lijstNietHerstelbaar (g : Ongeldigheidsgrond) :
    (Gevolg.lijstOngeldig g).herstelbaar = false ↔ g = .a_nietOpTijd ∨ g = .d_model ∨ g = .g_geenKandidaten := by
  cases g <;> decide

/-- Van de kandidaatgronden is niet herstelbaar: leeftijd, vestiging op twee plaatsen, meer lijsten, overlijden, het
maximum en uitsluiting in een andere lidstaat. -/
theorem art_I2_kandidaatNietHerstelbaar (g : Schrapgrond) :
    (Gevolg.kandidaatGeschrapt g).herstelbaar = false ↔ g ∈ [.d_leeftijd, .f_vestigingElders, .g_meerLijsten,
      .h_overleden, .i_teVeel, .y35c_uitgesloten] := by
  cases g <;> decide

/-- Art. I 6 lid 2 en S 4 lid 2: de aanduiding boven de lijst vervalt zonder verklaring van de gemachtigde, of als zij boven
meer lijsten voor dezelfde kieskring staat. -/
@[artikel "I 6" 2, artikel "S 4" 2]
def art_I6_lid2_aanduidingGeschrapt (verklaringOntbreekt bovenMeerLijsten : Bool) : Bool :=
  verklaringOntbreekt || bovenMeerLijsten

/-- Art. I 7 lid 1 en S 5 lid 1: beroep staat open voor een belanghebbende en voor iedere kiezer. -/
@[artikel "I 7" 1, artikel "S 5" 1]
def art_I7_beroepsgerechtigd (belanghebbende kiezer : Bool) : Bool := belanghebbende || kiezer

/-- Art. I 8 en S 6: een verzuim dat het bureau niet vooraf meldde, kan nog bij de Afdeling bestuursrechtspraak van de Raad van State worden
hersteld. -/
@[artikel "I 8", artikel "S 6"]
def art_I8_herstelInBeroep (g : Gevolg) (kennisgevingGedaan : Bool) : Bool := g.herstelbaar && !kennisgevingGedaan

/-! ## Art. I 12–I 16 en S 10–S 14: de nummering -/

/-- Een geldige lijst, lijstengroep of stel gelijkluidende lijsten (art. I 13). -/
@[artikel "I 13", artikel "S 11"]
structure TeNummeren where
  naam : Nat
  /-- De stemmen van de vorige verkiezing, als de groepering toen een zetel kreeg. Bij samenvoeging: de opgetelde stemmen
  (art. I 14 lid 2). -/
  vorigeStemmen : Option Nat
  /-- Het aantal kieskringen (Eerste Kamer: provincies) waarvoor de lijst geldt. -/
  kieskringen : Nat
  deriving DecidableEq, Repr

/-- Art. I 14 lid 2 en S 12 lid 2: bij samenvoeging tellen de stemmen op van de groeperingen met zetels, als (stemmen,
zetels). -/
@[artikel "I 14" 2, artikel "S 12" 2]
def art_I14_lid2_stemmen (groeperingen : List (Nat × Nat)) : Option Nat :=
  let met := groeperingen.filter (0 < ·.2)
  if met.isEmpty then none else some (met.map (·.1)).sum

/-- Art. I 14 en S 12: de lijsten in volgorde van nummer: eerst wie zetels had, op aantal stemmen; dan de andere, op aantal
kieskringen. Bij gelijke aantallen beslist het lot (laagste lotnummer voor). -/
@[artikel "I 12", artikel "I 14", artikel "S 10", artikel "S 12"]
def art_I14_volgorde (ls : List TeNummeren) (lot : Nat → Nat := id) : List Nat :=
  let waarde := fun (f : TeNummeren → Nat) p => ((ls.find? (·.naam == p)).map f).getD 0
  opStemmen (waarde fun l => l.vorigeStemmen.getD 0) lot ((ls.filter (·.vorigeStemmen.isSome)).map (·.naam)) ++
    opStemmen (waarde (·.kieskringen)) lot ((ls.filter (·.vorigeStemmen.isNone)).map (·.naam))

/-- Art. I 14: het lijstnummer. -/
@[artikel "I 14", artikel "S 12"]
def art_I14_nummer (ls : List TeNummeren) (naam : Nat) (lot : Nat → Nat := id) : Nat :=
  (art_I14_volgorde ls lot).idxOf naam + 1

/-- Art. I 16 lid 2: een lijst die pas in beroep geldig wordt, krijgt het volgende nummer. Wordt een lijst in beroep
ongeldig, dan houden de andere hun nummer (lid 1 en art. S 14). -/
@[artikel "I 16", artikel "S 14"]
def art_I16_lid2_nummer (laatsteNummer : Nat) : Nat := laatsteNummer + 1

/-! ## Voorbeelden -/

-- Een lijst van 51 namen: de laatste valt af, tenzij eerder een naam is geschrapt.
example : (art_I6_onderzoek .gemeenteraad 50 ((List.range 51).map ({ persoon := · }))).geschrapt =
    [(50, .i_teVeel)] := by decide
example : (art_I6_onderzoek .gemeenteraad 50
      ((List.range 51).map fun p => { persoon := p, instemming := p != 3 })).geschrapt = [(3, .b_instemming)] := by
  decide

-- Nummering: 20 en 10 hadden zetels; 40 geldt in meer kieskringen dan 30.
example : art_I14_volgorde [⟨10, some 500, 20⟩, ⟨20, some 900, 20⟩, ⟨30, none, 5⟩, ⟨40, none, 20⟩] =
    [20, 10, 40, 30] := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **De nummers lopen door van de zittende partijen naar de nieuwe.** Van vier lijsten krijgen de twee met zetels 1 en 2, naar stemmen; daarna komt wie in de meeste kringen meedoet. Een lijst die
pas in beroep geldig wordt, sluit achteraan aan. -/
theorem art_I14_nummers : let ls : List TeNummeren := [⟨10, some 500, 20⟩, ⟨20, some 900, 20⟩, ⟨30, none, 5⟩, ⟨40, none, 20⟩]
    [20, 10, 40, 30].map (art_I14_nummer ls) = [1, 2, 3, 4] ∧ art_I16_lid2_nummer (art_I14_nummer ls 30) = 5 := by decide

/-- Bij een samenvoeging tellen alleen de stemmen van partijen met een zetel; één zetel is genoeg. -/
theorem art_I14_lid2_alleenMetZetel : art_I14_lid2_stemmen [(500, 3), (200, 0)] = some 500 ∧ art_I14_lid2_stemmen [(500, 3), (200, 1)] = some 700 ∧ art_I14_lid2_stemmen [(200, 0)] = none := by decide

/-- De naam boven de lijst vervalt door elk van de twee gebreken, en beroep staat open voor elk van de twee groepen. -/
theorem art_I6_I7_elkApart (a b : Bool) : (art_I6_lid2_aanduidingGeschrapt a b = false ↔ a = false ∧ b = false) ∧ (art_I7_beroepsgerechtigd a b = false ↔ a = false ∧ b = false) := by
  cases a <;> cases b <;> decide

/-- **Herstellen bij de rechter kan alleen als het bureau het verzuim had moeten melden en dat niet deed.** Voor een kandidaat die op twee lijsten staat, helpt dat niet: dat is geen herstelbaar verzuim. -/
theorem art_I8_nietGemeld (k : Bool) : art_I8_herstelInBeroep (.kandidaatGeschrapt .b_instemming) k = !k ∧ art_I8_herstelInBeroep (.kandidaatGeschrapt .g_meerLijsten) k = false := by cases k <;> decide

/-- **Zonder betaling is een lijst ongeldig, tenzij de partij al een zetel had.** De Eerste Kamer kent geen waarborgsom. -/
theorem art_I5_betaling : let l : IngeleverdeLijst := { betalingsbewijs := false, kandidaten := [{ persoon := 1 }] }
    art_I5_ongeldig .gemeenteraad l = [.b_betaling] ∧ art_I5_ongeldig .gemeenteraad { l with betalingsbewijs := true } = [] ∧
      art_I5_ongeldig .gemeenteraad { l with voorgeschiedenis := .zelfdeAanduiding 1 } = [] ∧ art_I5_ongeldig .eersteKamer l = [] := by decide

/-- **Wie buiten Nederland woont, heeft een gemachtigde nodig**; alleen voor het kiescollege van niet-ingezetenen kan het ook met elektronische berichten. -/
theorem art_I6_gemachtigde (o : Vertegenwoordiging) : let k : KandidaatOpLijst := { persoon := 1, woontBuiten := true }
    art_I6_vanToepassing o k .c_gemachtigde = true ∧ art_I6_vanToepassing o { k with gemachtigde := true } .c_gemachtigde = false ∧
      (art_I6_vanToepassing o { k with elektronischeKennisgeving := true } .c_gemachtigde = false ↔ o = .kiescollegeNietIngezetenen) := by cases o <;> decide

/-- Alleen voor het Europees Parlement moet een kandidaat verklaren dat hij niet ook in een ander land op de lijst staat. -/
theorem art_Y17_alleenEuropa (o : Vertegenwoordiging) : (art_I6_vanToepassing o { persoon := 1, verklaringY13 := false } .y17_andereLidstaat = true ↔ o = .europeesParlement) ∧
    art_I6_vanToepassing o { persoon := 1 } .y17_andereLidstaat = false := by cases o <;> decide

/-- **Bij de Eerste Kamer mag iedereen de lijst brengen**, bij elk ander orgaan alleen een kiezer die zich identificeert. Te laat of volgens een verkeerd model is overal ongeldig. -/
theorem art_S3_inleveraar : let l : IngeleverdeLijst := { doorBevoegdeKiezer := false, geidentificeerd := false, kandidaten := [{ persoon := 1 }] }
    art_I5_ongeldig .eersteKamer l = [] ∧ art_I5_ongeldig .gemeenteraad l = [.e_onbevoegdeInleveraar, .f_identificatie] ∧
      art_I5_ongeldig .eersteKamer { l with opTijd := false, volgensModel := false } = [.a_nietOpTijd, .d_model] := by decide

end Wetgeving.Kieswet
