import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbareOrde
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling

/-!
# Wetboek van Strafrecht, Boek 2, titel XXVII: vernieling of beschadiging (art. 350–354b)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

De bestanddelen van art. 350, 350c, 351, 351bis en 352 staan in `GevaarEnVernieling`, omdat de APV ermee rekent. Art. 353
(vervolging bij familie) staat bij `art316_geldtVoor` in `Vermogen`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Art. 350 lid 1: een goed van een ander vernielen. -/
@[artikel "350" 1]
def art350_lid1 : Strafbepaling := strafbaar sr!"350" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 350 lid 2: een dier van een ander doden of beschadigen. -/
@[artikel "350" 2]
def art350_lid2 : Strafbepaling := strafbaar sr!"350" 2 (gevangenisOfBoete (jaar 5) .vijfde)
/-- Art. 350a lid 1: gegevens veranderen, wissen, ontoegankelijk maken of toevoegen. -/
@[artikel "350a" 1]
def art350a_lid1 : Strafbepaling := strafbaar sr!"350a" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 350a lid 3: schadelijke gegevens verspreiden. -/
@[artikel "350a" 3]
def art350a_lid3 : Strafbepaling := strafbaar sr!"350a" 3 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Art. 350b: aantasting van gegevens (lid 1) of verspreiding van schadelijke gegevens (lid 2) door schuld. -/
@[artikel "350b" 1, artikel "350b" 2]
def art350b (lid : Nat) : Strafbepaling :=
  strafbaar sr!"350b" lid { gevangenisOfBoete (maand 1) .tweede with hechtenis := some (.maanden 1) }
/-- Art. 350c lid 1: een geautomatiseerd werk of werk voor telecommunicatie aantasten. -/
@[artikel "350c" 1]
def art350c_lid1 : Strafbepaling := strafbaar sr!"350c" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 350d: hulpmiddelen (a) of toegangscodes (b) maken, verhandelen of bezitten voor art. 350a lid 1 of 350c. -/
@[artikel "350d"]
def art350d : Strafbepaling := strafbaar sr!"350d" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 351: een werk van algemeen nut of landsverdediging vernielen. -/
@[artikel "351"]
def art351 : Strafbepaling := strafbaar sr!"351" 0 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 351bis: hetzelfde door schuld. -/
@[artikel "351bis"]
def art351bis : Strafbepaling := strafbaar sr!"351bis" 0 (hechtenisOfBoete (.maanden 1) .tweede)
/-- Art. 352: een gebouw of vaartuig van een ander vernielen. -/
@[artikel "352"]
def art352 : Strafbepaling := strafbaar sr!"352" 0 (gevangenisOfBoete (jaar 4) .vierde)

/-- Art. 350: welk lid geldt? -/
@[artikel "350" 1, artikel "350" 2]
def art350_toepasselijk (f : Aantastingsfeiten) : Option Strafbepaling :=
  (if f.object.dier then art350_lid2 else art350_lid1).als (art350_vervuld f)

/-- Art. 350a lid 2 en 350c lid 2: art. 138b lid 2, 3 en 4 gelden ook hier, dus drie jaar bij een netwerk van getroffen computers
of oogmerk van bevoordeling, vijf bij ernstige schade of vitale infrastructuur, en een derde erbij ten behoeve van een buitenlandse mogendheid.
De straf in het eerste lid is gelijk aan die
van art. 138b lid 1. -/
@[artikel "350a" 2, artikel "350c" 2]
def metVerzwaring138b (b : Strafbepaling) (f : Bestokingsfeiten) : Strafbepaling :=
  if f.basis == art138b_lid1 && !f.voorMogendheid then b
  else { b with plaats := { b.plaats with lid := 2 }, straf := (f.basis.voorMogendheid f.voorMogendheid).straf }

/-- **Een vreemde staat die een ziekenhuissysteem laat wissen: zes jaar en acht maanden, een gewone dader vijf.** -/
theorem metVerzwaring138b_mogendheid (m : Bool) :
    (metVerzwaring138b art350a_lid1 { opzettelijkEnWederrechtelijkBelemmerd := false, vitaleInfrastructuur := true, voorMogendheid := m }).gevangenis =
      if m then jaar 6 + maand 8 else jaar 5 := by cases m <;> decide

/-- Art. 350a en 350b: de feiten bij aantasting van gegevens. -/
@[artikel "350a", artikel "350b"]
structure Gegevensfeiten where
  schuld : Schuld := .opzet
  wederrechtelijk : Bool := true
  /-- Digitale gegevens zijn veranderd, gewist, onbruikbaar of ontoegankelijk gemaakt, of er zijn gegevens toegevoegd. -/
  aangetast : Bool := false
  /-- Gegevens die bestemd zijn om schade aan te richten, zijn ter beschikking gesteld of verspreid. -/
  schadelijkeGegevensVerspreid : Bool := false
  /-- Art. 350a lid 4: met het oogmerk de schade door deze gegevens te beperken. -/
  oogmerkSchadeBeperken : Bool := false
  /-- Art. 350b lid 1: ernstige schade met betrekking tot die gegevens. -/
  ernstigeSchade : Bool := false
  verzwaring : Bestokingsfeiten := { opzettelijkEnWederrechtelijkBelemmerd := false }
  deriving DecidableEq, Repr

/-- Art. 350a en 350b: welke bepaling geldt? -/
@[artikel "350a" 1, artikel "350a" 2, artikel "350a" 3, artikel "350a" 4, artikel "350b" 1, artikel "350b" 2]
def Gegevensfeiten.toepasselijk (f : Gegevensfeiten) : Option Strafbepaling :=
  match f.schuld with
  | .opzet => art350a_lid3.als (f.wederrechtelijk && f.schadelijkeGegevensVerspreid && !f.oogmerkSchadeBeperken) <|>
      (metVerzwaring138b art350a_lid1 f.verzwaring).als (f.wederrechtelijk && f.aangetast)
  | .schuld => (art350b 1).als (f.wederrechtelijk && f.aangetast && f.ernstigeSchade) <|>
      (art350b 2).als (f.wederrechtelijk && f.schadelijkeGegevensVerspreid)
  | .geen => none

/-- **De onderzoeker die schade wil beperken, is alleen bij opzet vrij.** Art. 350a lid 4 geldt voor lid 3. Wie met hetzelfde
goede doel een virus bij ongeluk verspreidt, valt onder art. 350b lid 2, dat de uitzondering niet kent. -/
theorem art350b_zonderUitzondering :
    ({ schadelijkeGegevensVerspreid := true, oogmerkSchadeBeperken := true } : Gegevensfeiten).toepasselijk = none ∧
    ({ schuld := .schuld, schadelijkeGegevensVerspreid := true, oogmerkSchadeBeperken := true } : Gegevensfeiten).toepasselijk
      = some (art350b 2) := by decide

/-- Art. 350d: de bestanddelen. Een hulpmiddel moet hoofdzakelijk voor het misdrijf geschikt of ontworpen zijn. -/
@[artikel "350d"]
def art350d_vervuld (oogmerkArt350aLid1Of350c hulpmiddelHoofdzakelijkGeschikt toegangscode
    vervaardigdVerhandeldOfVoorhanden : Bool) : Bool :=
  oogmerkArt350aLid1Of350c && (hulpmiddelHoofdzakelijkGeschikt || toegangscode) && vervaardigdVerhandeldOfVoorhanden

/-- **Voorbereiden kost evenveel als doen.** Art. 350d stelt twee jaar op een hulpmiddel of wachtwoord voorhanden hebben,
precies zoveel als art. 350a en 350c op het wissen of platleggen zelf. Naar de algemene regel zou de voorbereiding straffeloos
zijn (art. 46: acht jaar), en de poging een derde minder. -/
theorem art350d_gelijk : art350d.straf = art350a_lid1.straf ∧ art350d.straf = art350c_lid1.straf ∧
    art350c_lid1.voorbereidingStrafbaar = false := by decide

/-- **Een dier is zwaarder beschermd dan een gebouw, en een gebouw zwaarder dan een werk van algemeen nut.** Op een dier staat vijf jaar, op een
gebouw vier, op een spoorlijn of dijk drie. Het algemene nut van een werk verlaagt de straf zelfs ten opzichte van een gewoon
gebouw. -/
theorem vernieling_volgorde : art350_lid1.gevangenis < art351.gevangenis ∧ art351.gevangenis < art352.gevangenis ∧
    art352.gevangenis < art350_lid2.gevangenis := by decide

/-- **Wie zijn eigen dijk of server sloopt, kan toch strafbaar zijn.** Art. 351 en 350c vragen niet dat het werk van een ander
is, art. 350 en 352 wel. -/
theorem vernieling_eigenWerk :
    let f : Aantastingsfeiten :=
      { aantasting := .vernielen, schuld := .opzet, wederrechtelijk := true
        object := { geautomatiseerdOfTelecom := true, algemeenNut := true, gebouwOfVaartuig := true }
        gevolgen := { gegevensverwerkingGehinderd := true } }
    f.vervuld = [.boek2 "350c", .boek2 "351"] := by decide

/-! ## Art. 354–354b: verzwaring -/

/-- Een vernieling met de omstandigheden die de straf verhogen. -/
@[artikel "354", artikel "354a"]
structure Vernielingsverzwaring where
  /-- Art. 354: arglistig gepleegd. -/
  arglistig : Bool := false
  /-- Art. 354: levensgevaar voor een ander te duchten. -/
  levensgevaarTeDuchten : Bool := false
  /-- Art. 354a lid 1: oogmerk een terroristisch misdrijf voor te bereiden of gemakkelijk te maken. -/
  oogmerkVoorbereiden : Bool := false
  /-- Art. 354a lid 2. -/
  oogmerk : Oogmerk := {}
  deriving DecidableEq, Repr

/-- Art. 354a: de artikelen waarvan de straf stijgt. -/
@[artikel "354a" 1, artikel "354a" 2]
def art354a_geldtVoor (a : Artikelnr) : Bool := srs!"350, 350a, 350c, 351, 352, 354".bevat a

/-- Art. 354 en 354a: de straf na verzwaring. Art. 354a noemt ook "feiten omschreven in art. 354"; daarom telt de verhoging
wegens een terroristisch oogmerk hier bovenop die van art. 354. Interpretatiekeuze: art. 354 omschrijft zelf geen feit, zodat
de vermelding ook als loos kan worden gelezen; dan gaat de verhoging uit van de gewone straf. -/
@[artikel "354", artikel "354a" 1, artikel "354a" 2]
def Vernielingsverzwaring.toegepast (v : Vernielingsverzwaring) (b : Strafbepaling) : Strafbepaling :=
  let b' := b.derdeHogerAls (v.arglistig || v.levensgevaarTeDuchten)
  if !art354a_geldtVoor b.plaats.artikel then b'
  else if v.oogmerk.terroristisch then strafbaar sr!"354a" 2 b'.straf.helftHoger
  else if v.oogmerkVoorbereiden then strafbaar sr!"354a" 1 b'.straf.terroristischVoorbereidend
  else b'

/-- **Twee verhogingen samen verdubbelen de straf.** Een derde erbij en daarna de helft is precies het dubbele: een gebouw
vernielen met levensgevaar en terroristisch oogmerk gaat van vier naar acht jaar. -/
theorem vernieling_verdubbeld (b : Strafbepaling) (h : b ∈ [art350_lid1, art350_lid2, art350a_lid1, art350a_lid3, art350c_lid1, art351, art352]) :
    (({ levensgevaarTeDuchten := true, oogmerk := { vreesAanjagen := true } } : Vernielingsverzwaring).toegepast b).gevangenis =
      2 * b.gevangenis := by
  revert b; decide

/-- **Hulpmiddelen voor een terroristische digitale aanval blijven bij twee jaar.** Art. 354a noemt art. 350d niet. Voor de
verwante hulpmiddelen van art. 139d is er evenmin een verhoging; art. 134a vangt een deel op, met acht jaar. -/
theorem art354a_zonder350d (v : Vernielingsverzwaring) (h : v.arglistig = false) (h' : v.levensgevaarTeDuchten = false) :
    v.toegepast art350d = art350d := by
  simp [Vernielingsverzwaring.toegepast, Strafbepaling.derdeHogerAls, h, h',
    show art354a_geldtVoor art350d.plaats.artikel = false by decide]

/-- Art. 354b: ontzetting van het kiesrecht bij een terroristisch oogmerk. -/
@[artikel "354b"]
def art354b_bijkomend (a : Artikelnr) (o : Oogmerk) : Bijkomend :=
  if art354a_geldtVoor a && o.terroristisch then { rechten := [.kiesrecht] } else {}

/-- De strafbepalingen van titel XXVII. -/
def titelXXVII : List Strafbepaling :=
  [art350_lid1, art350_lid2, art350a_lid1, art350a_lid3, art350b 1, art350b 2, art350c_lid1, art350d, art351, art351bis, art352]

end Wetgeving.WetboekVanStrafrecht
