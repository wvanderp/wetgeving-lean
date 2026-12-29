import Wetgeving.Rijk.RijkswetNederlanderschap.H01.Begrippen

/-!
# Rijkswet op het Nederlanderschap, hoofdstuk 3: optie

Bron: zie `H01/Begrippen.lean`. Art. 26 (oud-Nederlanders) staat hier ook, omdat het art. 6 lid 1 onder f aanpast.

De wet noemt zeventien gronden, a tot en met q. `art6_lid1_voldaan` toetst ze een voor een; `art6_bevestigd` voegt de
verklaring van verbondenheid, de weigeringsgronden en de herhaalde optie toe. Dat de optant geen Nederlander is, is
verondersteld.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-- De gronden van art. 6 lid 1. -/
@[artikel "6" 1]
inductive Optiegrond where
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n | o | p | q
  deriving DecidableEq, Repr

/-- Onder k–o: de band met een ouder die onder i of j valt. -/
@[artikel "6" 1]
inductive Ouderband where
  /-- k. -/
  | geboorte
  /-- l en m. -/
  | erkenning (op : Dag) (biologischeVaderAangetoond : Bool)
  /-- n; de dag van de uitspraak in eerste aanleg. -/
  | vaststellingOuderschap (eersteAanleg : Dag)
  /-- o; bij rechterlijke uitspraak in het Koninkrijk. -/
  | adoptie (eersteAanleg : Dag)
  deriving DecidableEq, Repr

/-- Art. 26: hoe een oud-Nederlander als meerderjarige een andere nationaliteit kreeg en het Nederlanderschap verloor. -/
@[artikel "26"]
structure Oudverlies where
  andereNationaliteitSinds : Dag
  /-- Onder a. -/
  daarGeborenEnWoonachtig : Bool := false
  /-- Onder b. -/
  vijfJaarDaarVoorMeerderjarigheid : Bool := false
  /-- Onder c. -/
  gehuwdMetOnderdaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 26 lid 1 en 2: het vereiste van toelating en hoofdverblijf vervalt, tenzij iemand na 1 april 2003 tien jaren
onderdaan van die andere staat is geweest. Die nationaliteit heeft hij hier nog steeds. -/
@[artikel "26" 1, artikel "26" 2]
def art26_vrijgesteld (o : Oudverlies) (verklaring : Dag) : Bool :=
  (o.daarGeborenEnWoonachtig || o.vijfJaarDaarVoorMeerderjarigheid || o.gehuwdMetOnderdaan) &&
    !jarenVol (some (max o.andereNationaliteitSinds inwerkingtreding2003)) 10 verklaring

/-- Voor wie de andere nationaliteit al op 1 april 2003 had, is art. 26 sinds 1 april 2013 uitgewerkt. -/
theorem art26_uitgewerkt (o : Oudverlies) (d : Dag) (h : o.andereNationaliteitSinds ≤ inwerkingtreding2003)
    (hd : Datum.nr ⟨2013, 4, 1⟩ ≤ d) : art26_vrijgesteld o d = false := by
  have h10 : Kalender.jarenLater inwerkingtreding2003 10 = Datum.nr ⟨2013, 4, 1⟩ := by decide +kernel
  simp [art26_vrijgesteld, jarenVol, Nat.max_eq_right h, h10, hd]

/-- De feiten over de optant. "Koninkrijk" is hier het Europese deel van Nederland, Aruba, Curaçao, Sint Maarten of een
openbaar lichaam. Een periode "sinds" loopt onafgebroken door tot de verklaring. -/
@[artikel "6" 1]
structure Optant where
  geboren : Datum
  /-- De dag van de optieverklaring. -/
  verklaring : Dag
  /-- Huwelijk of geregistreerd partnerschap, van belang voor de meerderjarigheid. -/
  verbintenis : Option Verbintenis := none
  geborenInKoninkrijk : Bool := false
  /-- Lid 7: geboren aan boord van een in het Koninkrijk te boek gesteld zeeschip of luchtvaartuig. -/
  geborenAanBoord : Bool := false
  /-- Onder a: nu toegelaten. -/
  toegelaten : Bool := false
  /-- Hoofdverblijf in het Koninkrijk. -/
  hoofdverblijfSinds : Option Dag := none
  /-- Toelating en hoofdverblijf in het Koninkrijk. -/
  verblijfSinds : Option Dag := none
  /-- Toelating voor onbepaalde tijd en hoofdverblijf in het Koninkrijk. -/
  verblijfOnbepaaldSinds : Option Dag := none
  /-- Onder q, 3°. -/
  stabielHoofdverblijfSinds : Option Dag := none
  staatloosSindsGeboorte : Bool := false
  /-- Onder q, 5°: kan in redelijkheid geen andere nationaliteit krijgen. -/
  geenAndereNationaliteitMogelijk : Bool := false
  /-- Onder c: begin van de verzorging en opvoeding door de Nederlander die hem heeft erkend. -/
  verzorgdDoorErkennerSinds : Option Dag := none
  /-- Onder d: begin van de verzorging en opvoeding door de Nederlander die samen met de niet-Nederlandse ouder het gezag
  heeft, na het instellen van dat gezag. -/
  verzorgdBijGezamenlijkGezagSinds : Option Dag := none
  /-- Onder d. -/
  hoofdverblijfInEigenLand : Bool := false
  /-- Onder f: ooit Nederlander of Nederlands onderdaan-niet-Nederlander. -/
  eerderNederlander : Bool := false
  /-- De grond waarop het Nederlanderschap verloren ging. -/
  verloren : Option Verliesgrond := none
  oudverlies : Option Oudverlies := none
  /-- Onder g. -/
  echtgenootVanNederlanderSinds : Option Dag := none
  /-- Onder i: bij de geboorte was de moeder Nederlander en de vader niet. -/
  moederNederlanderVaderNiet : Bool := false
  /-- Onder j: in het Koninkrijk geadopteerd door een vrouw die Nederlander was toen de uitspraak kracht van gewijsde kreeg;
  de dag van de uitspraak in eerste aanleg en die van de adoptie. -/
  adoptieDoorNederlandse : Option (Dag × Dag) := none
  /-- Onder k–o: de band met een ouder als bedoeld onder i of j die het Nederlanderschap heeft verkregen of eerder is
  overleden. -/
  ouderOnderIofJ : Option Ouderband := none
  /-- Onder p: met het Nederlanderschap ging het Unieburgerschap verloren en onevenredige gevolgen waren te voorzien. -/
  onevenredigVerliesUnieburgerschap : Bool := false
  /-- Lid 9: heeft het Nederlanderschap al eens door optie verkregen. -/
  eerderGeopteerd : Bool := false
  deriving DecidableEq, Repr

def Optant.meerderjarigOp (o : Optant) (d : Dag) : Bool := art1_lid1_b_meerderjarig o.geboren o.verbintenis d

/-- Meerderjarig bij de verklaring. -/
def Optant.meerderjarig (o : Optant) : Bool := o.meerderjarigOp o.verklaring

/-- Art. 6 lid 7: voor a en b telt geboorte aan boord als geboorte in het Koninkrijk. -/
@[artikel "6" 7]
def art6_lid7_geboren (o : Optant) : Bool := o.geborenInKoninkrijk || o.geborenAanBoord

/-- Art. 6 lid 1: voldoet de optant aan deze grond? -/
@[artikel "6" 1]
def art6_lid1_voldaan (o : Optant) : Optiegrond → Bool
  | .a => o.toegelaten && o.meerderjarig && art6_lid7_geboren o &&
      o.hoofdverblijfSinds.any fun s => decide (s ≤ o.geboren.nr)
  | .b => art6_lid7_geboren o && jarenVol o.verblijfSinds 3 o.verklaring && o.staatloosSindsGeboorte
  | .c => !o.meerderjarig && jarenVol o.verzorgdDoorErkennerSinds 3 o.verklaring
  | .d => !o.meerderjarig && jarenVol o.verzorgdBijGezamenlijkGezagSinds 3 o.verklaring && !o.hoofdverblijfInEigenLand
  | .e => o.meerderjarig && o.verblijfSinds.any fun s => decide (s ≤ (o.geboren.plusJaren 4).nr)
  | .f => o.meerderjarig && o.eerderNederlander &&
      o.verloren != some .art15_lid1_d && o.verloren != some .art15_lid1_e &&
      (jarenVol o.verblijfOnbepaaldSinds 1 o.verklaring || o.oudverlies.any (art26_vrijgesteld · o.verklaring))
  | .g => jarenVol o.echtgenootVanNederlanderSinds 3 o.verklaring && jarenVol o.verblijfSinds 15 o.verklaring
  | .h => oud o.geboren 65 o.verklaring && jarenVol o.verblijfSinds 15 o.verklaring
  | .i => decide (o.geboren.nr < inwerkingtreding) && o.moederNederlanderVaderNiet
  | .j => o.adoptieDoorNederlandse.any fun (ea, adoptie) => decide (adoptie < inwerkingtreding) && !o.meerderjarigOp ea
  | .k => o.ouderOnderIofJ == some .geboorte
  | .l => match o.ouderOnderIofJ with
      | some (.erkenning op _) => !oud o.geboren 7 op
      | _ => false
  | .m => match o.ouderOnderIofJ with
      | some (.erkenning op biologisch) => !o.meerderjarigOp op && biologisch
      | _ => false
  | .n => match o.ouderOnderIofJ with
      | some (.vaststellingOuderschap ea) => !o.meerderjarigOp ea
      | _ => false
  | .o => match o.ouderOnderIofJ with
      | some (.adoptie ea) => !o.meerderjarigOp ea
      | _ => false
  | .p => o.verloren.any (·.vanRechtswege) && o.onevenredigVerliesUnieburgerschap
  | .q => !oud o.geboren 21 o.verklaring && o.geborenInKoninkrijk && jarenVol o.stabielHoofdverblijfSinds 5 o.verklaring &&
      o.staatloosSindsGeboorte && o.geenAndereNationaliteitMogelijk

/-- Wie het Nederlanderschap kwijtraakte omdat hij zijn oude nationaliteit niet opgaf, kan niet als oud-Nederlander
opteren, hoelang hij hier ook woont. -/
theorem art6_f_nietNaNalaten (o : Optant) (h : o.verloren = some .art15_lid1_d ∨ o.verloren = some .art15_lid1_e) :
    art6_lid1_voldaan o .f = false := by rcases h with h | h <;> simp [art6_lid1_voldaan, h]

/-- Een staatloos kind van dertien, geboren aan boord van een Nederlands schip en hier opgegroeid zonder verblijfsrecht. -/
def voorbeeldAanBoord : Optant :=
  { geboren := ⟨2011, 1, 1⟩, verklaring := Datum.nr ⟨2024, 2, 9⟩, geborenAanBoord := true
    stabielHoofdverblijfSinds := some (Datum.nr ⟨2011, 2, 1⟩), staatloosSindsGeboorte := true
    geenAndereNationaliteitMogelijk := true }

/-- Lid 7 noemt alleen a en b. Voor de grond onder q telt geboorte aan boord dus niet; geboorte aan wal wel. -/
theorem art6_lid7_geldtNietVoorQ : art6_lid1_voldaan voorbeeldAanBoord .q = false ∧
    art6_lid1_voldaan { voorbeeldAanBoord with geborenInKoninkrijk := true } .q = true := by decide +kernel

/-! ## Beoordeling -/

/-- Wat de autoriteit verder beoordeelt. -/
@[artikel "6" 2, artikel "6" 4]
structure Optiebeoordeling where
  /-- Lid 4: ernstige vermoedens van gevaar voor de openbare orde, de goede zeden of de veiligheid van het Koninkrijk. -/
  gevaar : Bool := false
  /-- Lid 4: volkenrechtelijke verplichtingen verzetten zich tegen weigering. -/
  volkenrechtVerzetZich : Bool := false
  /-- Lid 2: bereid tot de verklaring van verbondenheid. -/
  bereidTotVerbondenheid : Bool := false
  afstand : Afstandseis := {}
  deriving DecidableEq, Repr

/-- Art. 6 lid 2 en lid 1 onder p, laatste zin: wie bereid moet zijn de verklaring van verbondenheid af te leggen. -/
@[artikel "6" 2]
def art6_lid2_verbondenheidVereist (o : Optant) (grond : Optiegrond) : Bool :=
  grond != .p && (o.meerderjarig || oud o.geboren 16 o.verklaring)

/-- Art. 6 lid 4, en lid 1 onder d, laatste zin: weigering wegens gevaar. Die geldt niet voor kinderen onder de zestien
die op grond van d opteren. -/
@[artikel "6" 4]
def art6_lid4_weigering (o : Optant) (grond : Optiegrond) (b : Optiebeoordeling) : Bool :=
  b.gevaar && !b.volkenrechtVerzetZich && !(grond == .d && !oud o.geboren 16 o.verklaring)

/-- Art. 6a lid 1: weigering omdat de optant onder e zijn andere nationaliteit niet opgeeft. -/
@[artikel "6a" 1]
def art6a_lid1_weigering (grond : Optiegrond) (b : Optiebeoordeling) : Bool := grond == .e && b.afstand.weigering

/-- Art. 6 lid 9: na een eerdere optie staan alleen f en p nog open. -/
@[artikel "6" 9]
def art6_lid9_open (o : Optant) (grond : Optiegrond) : Bool := !o.eerderGeopteerd || grond == .f || grond == .p

/-- Art. 6 en 6a: de autoriteit bevestigt de verkrijging. -/
@[artikel "6" 3, artikel "6a" 3]
def art6_bevestigd (o : Optant) (grond : Optiegrond) (b : Optiebeoordeling) : Bool :=
  art6_lid1_voldaan o grond && art6_lid9_open o grond && !art14_lid5_uitgesloten o.verloren &&
    (!art6_lid2_verbondenheidVereist o grond || b.bereidTotVerbondenheid) &&
    !art6_lid4_weigering o grond b && !art6a_lid1_weigering grond b

/-- Een tweede optie kan alleen onder f of p. -/
theorem art6_lid9_tweedeOptie (o : Optant) (grond : Optiegrond) (b : Optiebeoordeling) (he : o.eerderGeopteerd = true)
    (h : art6_bevestigd o grond b = true) : grond = .f ∨ grond = .p := by
  simp only [art6_bevestigd, art6_lid9_open, he, Bool.and_eq_true] at h
  cases grond <;> simp at h ⊢

/-- Wie zijn eerste optie onder e verspeelt doordat hij geen afstand doet, kan nooit opnieuw opteren: lid 9 laat f en p
over, f sluit hem uit en p vraagt verlies van rechtswege. -/
theorem art6_e_eenmalig (o : Optant) (grond : Optiegrond) (b : Optiebeoordeling) (he : o.eerderGeopteerd = true)
    (hv : o.verloren = some .art15_lid1_e) : art6_bevestigd o grond b = false := by
  cases h : art6_bevestigd o grond b with
  | false => rfl
  | true =>
    rcases art6_lid9_tweedeOptie o grond b he h with rfl | rfl <;>
      simp [art6_bevestigd, art6_lid1_voldaan, hv, Verliesgrond.vanRechtswege] at h

/-- De 65-plusser hoeft zijn oude nationaliteit niet op te geven; art. 6a geldt alleen voor e. -/
theorem art6a_alleenE (grond : Optiegrond) (b : Optiebeoordeling) (h : grond ≠ .e) : art6a_lid1_weigering grond b = false := by
  simp [art6a_lid1_weigering, h]

/-- Hier sinds zijn derde, nu twintig, met een nationaliteit die hij niet wil opgeven: geweigerd. Getrouwd met een
Nederlander: bevestigd. -/
example : let o : Optant := { geboren := ⟨2003, 6, 1⟩, verklaring := Datum.nr ⟨2024, 2, 9⟩
                              verblijfSinds := some (Datum.nr ⟨2006, 9, 1⟩) }
    let b : Optiebeoordeling := { bereidTotVerbondenheid := true, afstand := { andereNationaliteit := true } }
    art6_bevestigd o .e b = false ∧
      art6_bevestigd o .e { b with afstand := { b.afstand with gehuwdMetNederlander := true } } = true := by
  decide +kernel

/-! ## Termijn en kinderen -/

/-- Art. 6 lid 5 en 6a lid 6: de beslistermijn in weken: dertien, eenmaal te verlengen met ten hoogste dertien, en vier
erbij als de Minister om advies is gevraagd (art. 6a lid 4). -/
@[artikel "6" 5, artikel "6a" 6]
def art6_lid5_weken (verlenging : Nat) (adviesMinister : Bool) : Nat :=
  13 + min verlenging 13 + if adviesMinister then 4 else 0

/-- Langer dan dertig weken mag het nooit duren. -/
theorem art6_lid5_hoogstens (v : Nat) (a : Bool) : art6_lid5_weken v a ≤ 30 := by
  unfold art6_lid5_weken; split <;> omega

/-- Een kind dat in de optie van zijn ouder wil delen (ook een adoptiefouder als bedoeld in art. 11 lid 8). -/
@[artikel "6" 8]
structure Medeoptant where
  geboren : Datum
  verbintenis : Option Verbintenis := none
  /-- In de verklaring tot dat doel vermeld. -/
  vermeld : Bool
  /-- Sinds de verklaring toelating en hoofdverblijf in het Koninkrijk. -/
  verblijfSindsVerklaring : Bool
  /-- Vanaf zestien jaar: stemt uitdrukkelijk in en legt de verklaringen zelf af. -/
  stemtInEnVerklaart : Bool := false
  gevaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6 lid 8: het minderjarige kind deelt in de verkrijging. Bij c, d en p vervalt de eis van verblijf. -/
@[artikel "6" 8]
def art6_lid8_deelt (k : Medeoptant) (grond : Optiegrond) (verklaring : Dag) : Bool :=
  !art1_lid1_b_meerderjarig k.geboren k.verbintenis verklaring && k.vermeld &&
    (k.verblijfSindsVerklaring || grond == .c || grond == .d || grond == .p) &&
    (!oud k.geboren 16 verklaring || (k.stemtInEnVerklaart && !k.gevaar))

/-- Een kind dat niet in de verklaring staat, deelt nooit. -/
theorem art6_lid8_nietVermeld (k : Medeoptant) (grond : Optiegrond) (d : Dag) (h : k.vermeld = false) :
    art6_lid8_deelt k grond d = false := by simp [art6_lid8_deelt, h]

/-- Art. 26 lid 3: het kind van de oud-Nederlander van art. 26 lid 1 deelt zonder eis van verblijf. -/
@[artikel "26" 3]
def art26_lid3_deelt (k : Medeoptant) (verklaring : Dag) : Bool :=
  art6_lid8_deelt { k with verblijfSindsVerklaring := true } .f verklaring

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Het kind van een oud-Nederlander hoeft niet hier te wonen**, het kind van wie gewoon onder f opteert wel. Vermeld worden moet het in beide gevallen, en vanaf zestien stemt het zelf in. -/
theorem art26_lid3_zonderVerblijf (v i : Bool) : let d := Datum.nr ⟨2026, 9, 8⟩
    let k : Medeoptant := { geboren := ⟨2016, 1, 1⟩, vermeld := v, verblijfSindsVerklaring := false }
    art26_lid3_deelt k d = v ∧ art6_lid8_deelt k .f d = false ∧ art26_lid3_deelt { k with geboren := ⟨2010, 1, 1⟩, stemtInEnVerklaart := i } d = (v && i) := by cases v <;> cases i <;> decide +kernel

/-- Een volwassene van dertig zonder verdere feiten, en een kind van tien. -/
def voorbeeldoptant : Optant := { geboren := ⟨1996, 1, 1⟩, verklaring := Datum.nr ⟨2026, 9, 8⟩ }
def voorbeeldkind : Optant := { geboren := ⟨2016, 1, 1⟩, verklaring := Datum.nr ⟨2026, 9, 8⟩ }

/-- **Hier geboren of opgegroeid** (gronden a, b en e). Sinds de geboorte hier wonen is genoeg, ook na een geboorte op zee; een staatloze heeft drie jaar verblijf nodig; en wie later kwam, moet er vanaf zijn vierde verjaardag zijn
geweest. Een dag later is te laat. -/
theorem art6_a_b_e : let o := voorbeeldoptant
    let a := { o with toegelaten := true, geborenAanBoord := true, hoofdverblijfSinds := some (Datum.nr ⟨1996, 1, 1⟩) }
    art6_lid1_voldaan a .a = true ∧ art6_lid1_voldaan { a with hoofdverblijfSinds := some (Datum.nr ⟨1996, 1, 2⟩) } .a = false ∧ art6_lid1_voldaan { a with geborenAanBoord := false } .a = false ∧
      art6_lid1_voldaan { o with geborenInKoninkrijk := true, staatloosSindsGeboorte := true, verblijfSinds := some (Datum.nr ⟨2023, 9, 8⟩) } .b = true ∧
      art6_lid1_voldaan { o with geborenInKoninkrijk := true, staatloosSindsGeboorte := true, verblijfSinds := some (Datum.nr ⟨2023, 9, 9⟩) } .b = false ∧
      [(⟨2000, 1, 1⟩ : Datum), ⟨2000, 1, 2⟩].map (fun d => art6_lid1_voldaan { o with verblijfSinds := some d.nr } .e) = [true, false] := by decide +kernel

/-- **Opgevoed door een Nederlander** (c en d): drie jaar zorg, en alleen voor een minderjarige. Woont het kind in zijn eigen land, dan helpt d niet. -/
theorem art6_c_d : let k := voorbeeldkind
    [(⟨2023, 9, 8⟩ : Datum), ⟨2023, 9, 9⟩].map (fun d => art6_lid1_voldaan { k with verzorgdDoorErkennerSinds := some d.nr } .c) = [true, false] ∧
      [(⟨2023, 9, 8⟩ : Datum), ⟨2023, 9, 9⟩].map (fun d => art6_lid1_voldaan { k with verzorgdBijGezamenlijkGezagSinds := some d.nr } .d) = [true, false] ∧
      art6_lid1_voldaan { k with verzorgdBijGezamenlijkGezagSinds := some 0, hoofdverblijfInEigenLand := true } .d = false ∧
      art6_lid1_voldaan { voorbeeldoptant with verzorgdDoorErkennerSinds := some 0 } .c = false := by decide +kernel

/-- **Lang hier, en getrouwd of oud** (f, g en h). Een oud-Nederlander wacht één jaar. Een echtgenoot heeft drie jaar huwelijk en vijftien jaar verblijf nodig, een vijfenzestigplusser alleen het verblijf. -/
theorem art6_f_g_h : let o := voorbeeldoptant
    let lang := some (Datum.nr ⟨2011, 9, 8⟩); let net := some (Datum.nr ⟨2011, 9, 9⟩)
    [(⟨2025, 9, 8⟩ : Datum), ⟨2025, 9, 9⟩].map (fun d => art6_lid1_voldaan { o with eerderNederlander := true, verblijfOnbepaaldSinds := some d.nr } .f) = [true, false] ∧
      [lang, net].map (fun v => art6_lid1_voldaan { o with echtgenootVanNederlanderSinds := some (Datum.nr ⟨2023, 9, 8⟩), verblijfSinds := v } .g) = [true, false] ∧
      art6_lid1_voldaan { o with echtgenootVanNederlanderSinds := some (Datum.nr ⟨2023, 9, 9⟩), verblijfSinds := lang } .g = false ∧
      [lang, net].map (fun v => art6_lid1_voldaan { o with geboren := ⟨1961, 9, 8⟩, verblijfSinds := v } .h) = [true, false] ∧ art6_lid1_voldaan { o with geboren := ⟨1961, 9, 9⟩, verblijfSinds := lang } .h = false := by
  decide +kernel

/-- **Het onrecht van voor 1985** (i en j, en k tot en met o voor de volgende generatie). Tot en met 31 december 1984 gaf een Nederlandse moeder haar nationaliteit niet door; vanaf de dag erna geldt art. 3. Wie door zo iemand is erkend,
was toen nog geen zeven (l) of bewijst het vaderschap (m). -/
theorem art6_i_tot_o : let o := voorbeeldoptant
    [(⟨1984, 12, 31⟩ : Datum), ⟨1985, 1, 1⟩].map (fun g => art6_lid1_voldaan { o with geboren := g, moederNederlanderVaderNiet := true } .i) = [true, false] ∧
      art6_lid1_voldaan { o with geboren := ⟨1980, 1, 1⟩, adoptieDoorNederlandse := some (Datum.nr ⟨1984, 6, 1⟩, Datum.nr ⟨1984, 12, 31⟩) } .j = true ∧
      art6_lid1_voldaan { o with geboren := ⟨1980, 1, 1⟩, adoptieDoorNederlandse := some (Datum.nr ⟨1984, 6, 1⟩, Datum.nr ⟨1985, 1, 1⟩) } .j = false ∧
      art6_lid1_voldaan { o with ouderOnderIofJ := some .geboorte } .k = true ∧
      [(⟨2002, 12, 31⟩ : Datum), ⟨2003, 1, 1⟩].map (fun d => art6_lid1_voldaan { o with ouderOnderIofJ := some (.erkenning d.nr false) } .l) = [true, false] ∧
      [(⟨2013, 12, 31⟩ : Datum), ⟨2014, 1, 1⟩].map (fun d => art6_lid1_voldaan { o with ouderOnderIofJ := some (.erkenning d.nr true) } .m) = [true, false] ∧
      art6_lid1_voldaan { o with ouderOnderIofJ := some (.erkenning (Datum.nr ⟨2005, 1, 1⟩) false) } .m = false ∧
      [(⟨2013, 12, 31⟩ : Datum), ⟨2014, 1, 1⟩].map (fun d => (art6_lid1_voldaan { o with ouderOnderIofJ := some (.vaststellingOuderschap d.nr) } .n, art6_lid1_voldaan { o with ouderOnderIofJ := some (.adoptie d.nr) } .o)) =
        [(true, true), (false, false)] := by decide +kernel

/-- **Alleen verlies van rechtswege kan via het Unierecht worden hersteld** (p). Wie zijn Nederlanderschap zelf opgaf, of bij wie het is ingetrokken, kan dat niet. -/
theorem art6_p_vanRechtswege (g : Verliesgrond) : art6_lid1_voldaan { voorbeeldoptant with verloren := some g, onevenredigVerliesUnieburgerschap := true } .p = g.vanRechtswege ∧
    art6_lid1_voldaan { voorbeeldoptant with verloren := some g } .p = false := by cases g <;> decide

/-- **Vanaf zestien beloof je verbondenheid, bij herstel volgens het Unierecht niemand.** Een kind onder de zestien dat onder d opteert, kan niet op zijn gedrag worden geweigerd; onder c wel, en vanaf zestien ook onder d. -/
theorem art6_zestien (v : Bool) : let k := voorbeeldkind; let z := { voorbeeldkind with geboren := ⟨2010, 9, 8⟩ }; let b : Optiebeoordeling := { gevaar := true, volkenrechtVerzetZich := v }
    [art6_lid2_verbondenheidVereist k .c, art6_lid2_verbondenheidVereist z .c, art6_lid2_verbondenheidVereist voorbeeldoptant .e, art6_lid2_verbondenheidVereist voorbeeldoptant .p] = [false, true, true, false] ∧
      art6_lid4_weigering k .d b = false ∧ art6_lid4_weigering k .c b = !v ∧ art6_lid4_weigering z .d b = !v := by cases v <;> decide +kernel

/-- **Eén band met het andere land is genoeg voor de uitzondering van art. 26**, en na tien jaar is zij weg. Zonder band is er geen uitzondering. -/
theorem art26_eenBand (a b c : Bool) : let o : Oudverlies := { andereNationaliteitSinds := Datum.nr ⟨2016, 9, 9⟩, daarGeborenEnWoonachtig := a, vijfJaarDaarVoorMeerderjarigheid := b, gehuwdMetOnderdaan := c }
    art26_vrijgesteld o (Datum.nr ⟨2026, 9, 8⟩) = (a || b || c) ∧ art26_vrijgesteld o (Datum.nr ⟨2026, 9, 9⟩) = false := by cases a <;> cases b <;> cases c <;> decide +kernel

/-- De gronden k tot en met o vragen elk hun eigen band met de ouder: wie als kind is geboren, kan niet via erkenning, vaststelling of adoptie opteren, en andersom. -/
theorem art6_k_tot_o_eigenBand : [Ouderband.geboorte, .erkenning 0 true, .vaststellingOuderschap 0, .adoptie 0].map (fun b =>
    [Optiegrond.k, .l, .m, .n, .o].filter (art6_lid1_voldaan { voorbeeldoptant with ouderOnderIofJ := some b })) = [[.k], [.l, .m], [.n], [.o]] ∧
    [Optiegrond.k, .l, .m, .n, .o].any (art6_lid1_voldaan voorbeeldoptant) = false := by decide +kernel

end Wetgeving.RijkswetNederlanderschap
