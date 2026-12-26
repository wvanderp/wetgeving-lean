import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Slachtoffer
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.UitdrukkingenStrafrecht

/-!
# Wetboek van Strafvordering, Boek 3, titel VIII: herziening (art. 457–482i)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Artikelnr jaar)

/-! ## Ten voordele (art. 457–481) -/

/-- De gronden voor herziening ten voordele (art. 457 lid 1). -/
@[artikel "457" 1]
inductive Herzieningsgrond where
  /-- a: onverenigbare bewezenverklaringen. -/
  | onverenigbaar
  /-- b: een schending vastgesteld door het EHRM, waarvan herziening het herstel vraagt. -/
  | ehrm (nodigVoorHerstel : Bool)
  /-- c: een nieuw gegeven ("novum"). -/
  | novum (onbekendBijRechter ernstigVermoeden : Bool)
  deriving DecidableEq, Repr

/-- Waartoe het onderzoek met het novum vermoedelijk zou hebben geleid (art. 457 lid 1 onder c). -/
@[artikel "457" 1]
inductive AndereUitkomst where
  | vrijspraak
  | ontslag
  | nietOntvankelijk
  /-- Een minder zware strafbepaling. -/
  | lichtereBepaling
  /-- Alleen een lagere straf binnen dezelfde bepaling. -/
  | lagereStraf
  deriving DecidableEq, Repr

@[artikel "457" 1]
def AndereUitkomst.volstaat (u : AndereUitkomst) : Bool := u != .lagereStraf

/-- Art. 457 lid 1: is er een grond? -/
@[artikel "457" 1]
def Herzieningsgrond.aanwezig (uitkomst : AndereUitkomst) : Herzieningsgrond → Bool
  | .onverenigbaar => true
  | .ehrm nodig => nodig
  | .novum onbekend vermoeden => onbekend && vermoeden && uitkomst.volstaat

/-- **Nieuwe feiten die alleen een lagere straf zouden geven, zijn geen grond voor herziening.** -/
theorem art457_lagereStraf (a b : Bool) : (Herzieningsgrond.novum a b).aanwezig .lagereStraf = false := by cases a <;> cases b <;> rfl

/-- Welke uitspraken herzienbaar zijn: een onherroepelijke veroordeling, of ontslag met een maatregel van art. 37a Sr (lid 2). -/
@[artikel "457" 1, artikel "457" 2, artikel "465" 1]
def art457_herzienbaar (onherroepelijk veroordeling ontslagMetTbs : Bool) : Bool := onherroepelijk && (veroordeling || ontslagMetTbs)

/-- Wie herziening kan aanvragen (art. 457 lid 1 en 458 lid 1). -/
@[artikel "457" 1, artikel "458" 1]
inductive Aanvrager where
  | procureurGeneraal
  | gewezenVerdachte
  | partner
  | rechteLijn
  | zijlijn (graad : Nat)
  deriving DecidableEq, Repr

/-- Art. 458 lid 1: na overlijden de partner, dan de rechte lijn, dan de zijlijn tot en met de tweede graad; elk pas als de vorige ontbreekt of niet
wil of kan. `partnerBeschikbaar` en `rechteLijnBeschikbaar`: aanwezig, in staat en bereid. -/
@[artikel "458" 1, artikel "458" 2]
def Aanvrager.bevoegd (overleden partnerBeschikbaar rechteLijnBeschikbaar : Bool) : Aanvrager → Bool
  | .procureurGeneraal => true
  | .gewezenVerdachte => !overleden
  | .partner => overleden && partnerBeschikbaar
  | .rechteLijn => overleden && !partnerBeschikbaar && rechteLijnBeschikbaar
  | .zijlijn graad => overleden && !partnerBeschikbaar && !rechteLijnBeschikbaar && decide (graad ≤ 2)

/-- Art. 458 lid 3 en 4: na overlijden kan geen straf meer volgen; overlijdt hij tijdens de zaak, dan gaat die door met een vertegenwoordiger. -/
@[artikel "458" 3, artikel "458" 4]
def art458_strafMogelijk (overleden : Bool) : Bool := !overleden

/-- Art. 458 lid 5, 459 en 460: onder de zestien, onder curatele of bij een stoornis kan de wettelijk vertegenwoordiger; de aanvraag gaat altijd via een
raadsman, schriftelijk en met stukken. -/
@[artikel "458" 5, artikel "459", artikel "460" 1, artikel "460" 2, artikel "460" 3]
def art460_vormvereisten (doorPG doorRaadsman schriftelijk grondenMetStukken kopieUitspraak : Bool) : Bool :=
  schriftelijk && (doorPG || (doorRaadsman && grondenMetStukken && kopieUitspraak))

/-- Art. 461 lid 1–5: kan de veroordeelde vooraf een onderzoek vragen? Bij een feit met twaalf jaar of meer en een ernstig geschokte rechtsorde.
`straf`: het strafmaximum. -/
@[artikel "461" 1, artikel "461" 2, artikel "461" 5]
def art461_onderzoek (feit : Feit) (rechtsordeErnstigGeschokt doorRaadsman gemotiveerd : Bool) : Bool :=
  feit.jarenOfMeer 12 && rechtsordeErnstigGeschokt && doorRaadsman && gemotiveerd

/-- Art. 461 lid 3 en 4: een ontvankelijk verzoek wordt alleen afgewezen bij te weinig aanwijzingen of als het onderzoek niet nodig is. -/
@[artikel "461" 3, artikel "461" 4]
def art461_toewijzen (voldoendeAanwijzingen noodzakelijk : Bool) : Bool := voldoendeAanwijzingen && noodzakelijk

/-- Art. 462: advies van de commissie is verplicht bij een opgelegde straf van zes jaar of meer (in dagen), tenzij de uitkomst al duidelijk is. Afwijken
van het openbare advies vraagt redenen. -/
@[artikel "462" 1, artikel "462" 2, artikel "462" 3, artikel "462" 4]
def art462_adviesVerplicht (opgelegd : Nat) (kennelijkDuidelijk : Bool) : Bool := decide (jaar 6 ≤ opgelegd) && !kennelijkDuidelijk

/-- **Een veroordeelde met een straf onder de zes jaar kan het onderzoek vragen, maar niet het advies afdwingen.** -/
theorem art462_onderZesJaar (d : Nat) (h : d < jaar 6) (k : Bool) : art462_adviesVerplicht d k = false := by
  have : ¬ jaar 6 ≤ d := Nat.not_le.mpr h
  simp [art462_adviesVerplicht, this]

/-- Art. 463 en 464: het onderzoeksteam bestaat uit mensen die niet eerder bij de zaak betrokken waren, onder leiding van de procureur-generaal; het heeft
de genoemde opsporingsbevoegdheden. De raadsman wordt bij verhoren uitgenodigd. -/
@[artikel "463" 1, artikel "463" 2, artikel "463" 3, artikel "463" 4, artikel "463" 5, artikel "463" 6, artikel "464" 1, artikel "464" 2]
def art463_teamlid (eerderBetrokken : Bool) : Bool := !eerderBetrokken

/-- Art. 464a lid 1: raadsheren die op de cassatie beslisten, doen niet mee. Voor de procureur-generaal geldt dat slechts "bij voorkeur" (lid 2). -/
@[artikel "464a" 1, artikel "464a" 2]
def art464a_raadsheer (besliteOpCassatie : Bool) : Bool := !besliteOpCassatie

/-- Art. 465 lid 2: een beroep op het EHRM moet binnen drie maanden na bekendheid; te laat *kan* niet-ontvankelijk zijn. Maand als dertig dagen.
Voor een nieuw gegeven (onder c) noemt de wet geen termijn. -/
@[artikel "465" 2]
def art465_binnenTermijn (bekend ingediend : Dag) : Bool := tijdig bekend (art136_maand 3) ingediend

/-- Wat de Hoge Raad op de aanvraag doet (art. 465, 470–472). -/
@[artikel "465" 1, artikel "465" 3, artikel "465" 4, artikel "465" 5, artikel "470", artikel "471" 1, artikel "472" 1, artikel "472" 2]
inductive Herzieningsbeslissing where
  | nietOntvankelijk
  | afwijzing
  /-- Art. 471: vernietigen en verwijzen; de veroordeelde is van rechtswege vrij. -/
  | vernietigenEnVerwijzen
  /-- Art. 472: tenuitvoerlegging opschorten en verwijzen. -/
  | opschortenEnVerwijzen
  /-- Art. 472 lid 1: alleen bij een schending vastgesteld door het EHRM. -/
  | zelfAfdoen
  deriving DecidableEq, Repr

@[artikel "465" 1, artikel "465" 3, artikel "470", artikel "471" 1, artikel "471" 2, artikel "472" 1, artikel "472" 2]
def Herzieningsgrond.beslissing (g : Herzieningsgrond) (u : AndereUitkomst) (ontvankelijk kanZelfAfdoen : Bool) : Herzieningsbeslissing :=
  if !ontvankelijk then .nietOntvankelijk
  else if !g.aanwezig u then .afwijzing
  else match g with
    | .onverenigbaar => .vernietigenEnVerwijzen
    | .ehrm _ => if kanZelfAfdoen then .zelfAfdoen else .opschortenEnVerwijzen
    | .novum _ _ => .opschortenEnVerwijzen

/-- **Een novum vernietigt het vonnis nog niet**: de zaak gaat terug naar een hof, dat het vonnis ook in stand kan laten (art. 472 lid 2). Alleen bij
onverenigbare vonnissen vernietigt de Hoge Raad zelf. -/
theorem art472_novum (u : AndereUitkomst) (a b k : Bool) : (Herzieningsgrond.novum a b).beslissing u true k ≠ .vernietigenEnVerwijzen := by
  simp only [Herzieningsgrond.beslissing]
  split
  · decide
  · split <;> decide

/-- Art. 466 lid 2 en 3: de rechtsdag is niet eerder dan zes weken na toezending van de onderzoeksresultaten, aangezegd minstens tien dagen vooraf. -/
@[artikel "466" 1, artikel "466" 2, artikel "466" 3]
def art466_rechtsdag (toegezonden : Option Dag) (aangezegd rechtsdag : Dag) : Bool :=
  toegezonden.all (fun t => decide (t + weken 6 ≤ rechtsdag)) && decide (aangezegd + 10 ≤ rechtsdag)

/-- Art. 467–469: enkelvoudige kamer, meervoudig bij toelichting en uitspraak; conclusie, reactie binnen twee weken, en zo nodig nader onderzoek.
**Art. 469 lid 3 verwijst voor de aanmaning naar art. 216 lid 2, maar die staat sinds de wijziging in art. 216a lid 2.** -/
@[artikel "467" 1, artikel "467" 2, artikel "467" 3, artikel "468" 1, artikel "468" 2, artikel "468" 3, artikel "468" 4, artikel "468" 5,
  artikel "469" 1, artikel "469" 2, artikel "469" 3, artikel "469" 4, artikel "469" 5, artikel "469" 6]
def art468_reactieTot (afschriftVerzonden : Dag) : Dag := uitersteDag afschriftVerzonden (weken 2)

/-- Art. 471 lid 3 en 472 lid 3: wie vastzit komt van rechtswege vrij, tenzij de Hoge Raad gevangenhouding beveelt (art. 473). -/
@[artikel "471" 3, artikel "472" 3, artikel "473" 1]
def art471_vrij (gevangenhouding : Bool) : Bool := !gevangenhouding

/-- Art. 473 lid 1: gevangenhouding voor onbepaalde tijd, maar nooit langer dan het restant van de straf, in dagen. -/
@[artikel "473" 1, artikel "473" 2, artikel "473" 3, artikel "473" 4]
def art473_maximum (straf uitgezeten : Nat) : Nat := straf - uitgezeten

/-- Herziening en gevangenhouding samen kosten nooit meer dan de oorspronkelijke straf. -/
theorem art473_nooitMeer (straf uit g : Nat) (u : uit ≤ straf) (h : g ≤ art473_maximum straf uit) : uit + g ≤ straf := by
  have h' : g ≤ straf - uit := h
  omega

/-- Art. 474–476: gemotiveerd en openbaar; daarna het rechtsgeding bij het hof, zonder verzwaring van de tenlastelegging (art. 312 geldt niet) en zonder
raadsheren die al onderzoek deden. -/
@[artikel "474", artikel "475", artikel "476" 1, artikel "476" 2, artikel "476" 3, artikel "476" 4, artikel "476" 5]
def art476_raadsheer (deedOnderzoek : Bool) : Bool := !deedOnderzoek

/-- Art. 477 en 482h: doet de Hoge Raad zelf recht, dan met tien raadsheren; bij gelijke stemmen wint de gewezen verdachte. `voor`: het aantal stemmen voor
een uitspraak in zijn nadeel. -/
@[artikel "477" 1, artikel "477" 2, artikel "482h" 1, artikel "482h" 2, artikel "482h" 3]
def art477_inNadeel (voor : Nat) : Bool := decide (10 < 2 * voor)

/-- Er zijn zes van de tien stemmen nodig. -/
theorem art477_zes (v : Nat) : art477_inNadeel v = true ↔ 6 ≤ v := by simp only [art477_inNadeel, decide_eq_true_eq]; omega

/-- Art. 478 en 479: de straf na herziening mag niet zwaarder zijn dan eerst of dan wat na gratie overbleef; wat al is uitgezeten gaat eraf. In
dagen. -/
@[artikel "478" 1, artikel "478" 2, artikel "478" 3, artikel "479" 1, artikel "479" 2]
def art478_magOpleggen (oorspronkelijk : Nat) (naGratie : Option Nat) (nieuw : Nat) : Bool := decide (nieuw ≤ naGratie.getD oorspronkelijk)

/-- **Na volledige gratie kan herziening nooit nog een straf opleveren.** -/
theorem art479_gratie (o n : Nat) (h : 0 < n) : art478_magOpleggen o (some 0) n = false := by
  simp only [art478_magOpleggen, Option.getD_some, decide_eq_false_iff_not]; omega

/-- Art. 481 lid 2: de misdrijven met minder dan acht jaar waarbij het slachtoffer ook de invrijheidstelling hoort. -/
@[artikel "481" 2]
def art481_genoemd (artikel : Artikelnr) (lid : Nat) : Bool :=
  srs!"252, 285, 285b, 306 t/m 308, 318".bevat artikel || (srs!"241, 245, 273f".bevat artikel && lid == 1) ||
    (srs!"300, 301".bevat artikel && (lid == 2 || lid == 3))

/-- Art. 481: het slachtoffer hoort op verzoek de uitkomst; invrijheidstelling bij een misdrijf van acht jaar of meer, een genoemd misdrijf of overtreding van
art. 6 Wegenverkeerswet 1994. -/
@[artikel "481" 1, artikel "481" 2]
def art481_invrijheidstelling (feit : Feit) (plaats : Option (Artikelnr × Nat)) (art6WVW verzocht : Bool) : Bool :=
  verzocht && (feit.jarenOfMeer 8 || art6WVW || plaats.any fun p => art481_genoemd p.1 p.2)

/-- **Niet elk slachtoffer dat op de zitting mocht spreken, hoort na herziening dat de dader vrijkomt.** Bij schuldaanranding (art. 240), schuldverkrachting
(art. 242) en schending van de geweldsinstructie (art. 372 Sr) is er spreekrecht, maar art. 481 noemt ze niet; bij opzetaanranding (art. 241 lid 1)
is er allebei. -/
theorem art481_smallerDanSpreekrecht : ([sr!"240", sr!"242", sr!"372"].all fun a => art51e_genoemd a 1 && !art481_genoemd a 1) = true ∧
    (art51e_genoemd sr!"241" 1 && art481_genoemd sr!"241" 1) = true := by decide

/-- Bij schuldaanranding (twee jaar, art. 240 Sr) blijft het bericht van vrijlating ook uit als het slachtoffer erom vraagt; bij opzetaanranding (zes jaar) komt
het alleen op verzoek. -/
theorem art481_schuldaanranding (verzocht : Bool) :
    art481_invrijheidstelling ⟨.misdrijf, .strafrecht "240", WetboekVanStrafrecht.gevangenisOfBoete (WetboekVanStrafrecht.jaar 2) .vierde⟩
      (some (sr!"240", 0)) false verzocht = false ∧
    art481_invrijheidstelling ⟨.misdrijf, .strafrecht "241" (some 1), WetboekVanStrafrecht.gevangenisOfBoete (WetboekVanStrafrecht.jaar 6) .vierde⟩
      (some (sr!"241", 1)) false verzocht = verzocht := by cases verzocht <;> decide

/-! ## Ten nadele (art. 482a–482i) -/

/-- De gronden voor herziening ten nadele (art. 482a lid 1 en 2). -/
@[artikel "482a" 1, artikel "482a" 2, artikel "482a" 3]
inductive NadeligeGrond where
  /-- a: een novum. `dodelijk`: een opzettelijk misdrijf met de dood tot gevolg, voltooid en als dader (lid 5); `bekentenis` of `technisch` (lid 3). -/
  | novum (dodelijk bekentenis technisch : Bool)
  /-- b: valse stukken. -/
  | valseStukken
  /-- c: meineed. -/
  | meineed
  /-- d: omkoping, dwang of bedreiging door de verdachte. -/
  | beinvloeding
  /-- Lid 2: een omgekochte rechter (art. 364 Sr). -/
  | omgekochteRechter
  deriving DecidableEq, Repr

/-- Art. 482a lid 1, 2, 3 en 5: kan de vrijspraak worden herzien? `vermoeden`: ernstig vermoeden dat het een veroordeling was geworden; alleen bij een
omgekochte rechter is dat niet nodig. -/
@[artikel "482a" 1, artikel "482a" 2, artikel "482a" 3, artikel "482a" 5]
def NadeligeGrond.aanwezig (goedeRechtsbedeling vermoeden : Bool) : NadeligeGrond → Bool
  | .novum dodelijk bekentenis technisch => goedeRechtsbedeling && vermoeden && dodelijk && (bekentenis || technisch)
  | .valseStukken | .meineed | .beinvloeding => goedeRechtsbedeling && vermoeden
  | .omgekochteRechter => true

/-- **Een nieuwe ooggetuige brengt een vrijgesproken moordenaar niet terug voor de rechter**: alleen een geloofwaardige bekentenis of technisch onderzoek
telt. -/
theorem art482a_ooggetuige (g v d : Bool) : (NadeligeGrond.novum d false false).aanwezig g v = false := by cases g <;> cases v <;> cases d <;> rfl

/-- **Ook na een bekentenis van een verkrachting zonder dodelijke afloop blijft de vrijspraak staan.** -/
theorem art482a_nietDodelijk (g v b t : Bool) : (NadeligeGrond.novum false b t).aanwezig g v = false := by
  cases g <;> cases v <;> cases b <;> cases t <;> rfl

/-- Art. 482a lid 4: onrechtmatig verkregen bewijs dat een recht van de gewezen verdachte schond, telt niet. -/
@[artikel "482a" 4]
def art482a_bewijsTelt (onrechtmatig inbreukOpRecht : Bool) : Bool := !(onrechtmatig && inbreukOpRecht)

/-- Een aanvraag ten nadele (art. 482b). -/
@[artikel "482b" 1, artikel "482b" 2, artikel "482b" 3]
structure NadeligeAanvraag where
  grond : NadeligeGrond
  doorCollege : Bool := true
  metGrondenEnKopie : Bool := true
  verjaard : Bool := false
  overleden : Bool := false
  /-- Lid 3 onder c: voor dit feit al eerder herziening op een novum gevorderd. -/
  eerderGevorderd : Bool := false
  onherroepelijkNederlands : Bool := true
  deriving DecidableEq, Repr

/-- Art. 482b lid 1–6: is de aanvraag ontvankelijk? -/
@[artikel "482b" 1, artikel "482b" 2, artikel "482b" 3, artikel "482b" 4, artikel "482b" 5, artikel "482b" 6]
def NadeligeAanvraag.ontvankelijk (a : NadeligeAanvraag) : Bool :=
  a.doorCollege && a.metGrondenEnKopie && !a.verjaard && !a.overleden && a.onherroepelijkNederlands &&
    !(a.eerderGevorderd && (match a.grond with | .novum .. => true | _ => false))

/-- **Eén kans op een novum**: mislukt de aanvraag, dan helpt een tweede bekentenis niet; bij meineed mag het College het opnieuw proberen. -/
theorem art482b_eenKans : ({ grond := .novum true true false, eerderGevorderd := true } : NadeligeAanvraag).ontvankelijk = false ∧
    ({ grond := .meineed, eerderGevorderd := true } : NadeligeAanvraag).ontvankelijk = true := by decide

/-- Art. 482c en 482d: opsporingsbevoegdheden niet tegen de gewezen verdachte, behalve via een vordering bij een rechter-commissaris van een vreemde
rechtbank, met instemming van het College; de verdachte wordt gehoord tenzij het onderzoek dringend anders eist. -/
@[artikel "482c" 1, artikel "482c" 2, artikel "482c" 3, artikel "482c" 4, artikel "482c" 5, artikel "482c" 6, artikel "482c" 7]
def art482c_vordering (kansOpGegrond dringendNoodzakelijk instemmingCollege rechtbankBuitenRessort : Bool) : Bool :=
  kansOpGegrond && dringendNoodzakelijk && instemmingCollege && rechtbankBuitenRessort

/-- Art. 482d: veertien dagen hoger beroep bij de rechtbank, voor de verdachte vanaf de betekening. -/
@[artikel "482d" 1, artikel "482d" 2, artikel "482d" 3]
def art482d_beroepTot (beschikking betekening : Dag) (doorVerdachte : Bool) : Dag := uitersteDag (if doorVerdachte then betekening else beschikking) 14

/-- Art. 482e lid 2, 482f lid 1 en 482g lid 4: voorlopige hechtenis alleen bij ernstig vluchtgevaar of voor de waarheidsvinding, en niet om hem te laten
verklaren. Bij de rechter-commissaris ook met verlof van de rechtbank. -/
@[artikel "482e" 1, artikel "482e" 2, artikel "482e" 4, artikel "482e" 5, artikel "482f" 1, artikel "482g" 4]
def art482e_hechtenis (vluchtgevaar waarheidsvinding alleenVoorVerklaring : Bool) : Bool := vluchtgevaar || (waarheidsvinding && !alleenVoorVerklaring)

/-- Art. 482e lid 3: de bewaring (veertien dagen, art. 64) kan hier één keer worden verlengd: samen hoogstens achtentwintig dagen. -/
@[artikel "482e" 3]
def art482e_bewaringMaximum : Nat := 14 + 14

/-- Art. 482f lid 1 en 2: de gevangenhouding tijdens de aanvraag loopt tot zestig dagen na de beslissing; bij afwijzing onmiddellijk vrij. -/
@[artikel "482f" 1, artikel "482f" 2]
def art482f_geldigTot (beslissing : Dag) (gegrond : Bool) : Dag := if gegrond then beslissing + 60 else beslissing

/-- Art. 482f lid 3 en 482g lid 5: schadevergoeding is mogelijk als de aanvraag faalt of geen straf volgt (art. 533 e.v.). -/
@[artikel "482f" 3, artikel "482g" 5]
def art482f_vergoeding (aanvraagGefaald geenStrafOfMaatregel : Bool) : Bool := aanvraagGefaald || geenStrafOfMaatregel

/-- Art. 482g lid 1–3: verwijzing naar een rechtbank buiten het ressort van een hof dat de zaak kent; wie onderzoek deed, zit niet. -/
@[artikel "482g" 1, artikel "482g" 2, artikel "482g" 3]
def art482g_rechtbank (kendeZaak inRessortVanHofDatZaakKende : Bool) : Bool := !kendeZaak && !inRessortVanHofDatZaakKende

/-- Art. 482i: de gewezen verdachte zonder raadsman krijgt er een, in elke fase. -/
@[artikel "482i" 1, artikel "482i" 2]
def art482i_aanwijzen (heeftRaadsman : Bool) : Bool := !heeftRaadsman

end Wetgeving.WetboekVanStrafvordering
