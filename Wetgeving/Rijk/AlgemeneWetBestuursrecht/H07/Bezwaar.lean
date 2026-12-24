import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, hoofdstuk 7: horen, beslistermijn en kosten in bezwaar

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 7:1a lid 2, 7:2 lid 1, 7:3, 7:10 lid 1 en 3
en 7:15 lid 2 en 3.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Een bezwaarschrift, voor zover het telt bij een verzoek om rechtstreeks beroep (art. 7:1a). -/
@[artikel "7:1a" 2]
structure Art7_1a_Bezwaarschrift where
  /-- Lid 1: het vraagt om in te stemmen met rechtstreeks beroep bij de bestuursrechter. -/
  verzoekRechtstreeksBeroep : Bool
  kennelijkNietOntvankelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:1a lid 2: het verzoek wordt in ieder geval afgewezen als een ander bezwaarschrift tegen het besluit zo'n
verzoek niet bevat, tenzij dat andere bezwaarschrift kennelijk niet-ontvankelijk is. -/
@[artikel "7:1a" 2]
def art7_1a_lid2_afwijzen (andereBezwaarschriften : List Art7_1a_Bezwaarschrift) : Bool :=
  andereBezwaarschriften.any fun b => !b.verzoekRechtstreeksBeroep && !b.kennelijkNietOntvankelijk

/-- Art. 7:3: gronden om van horen af te zien. -/
@[artikel "7:3"]
structure Hooruitzondering where
  /-- a -/
  kennelijkNietOntvankelijk : Bool := false
  /-- b -/
  kennelijkOngegrond : Bool := false
  /-- c -/
  afgezien : Bool := false
  /-- d -/
  nietTijdigVerklaard : Bool := false
  /-- e, eerste deel: aan het bezwaar wordt volledig tegemoetgekomen. -/
  volledigTegemoet : Bool := false
  /-- e, tweede deel: andere belanghebbenden kunnen daardoor in hun belangen worden geschaad. -/
  anderenGeschaad : Bool := false
  deriving DecidableEq, Repr

@[artikel "7:3"]
def art7_3_magAfzien (u : Hooruitzondering) : Bool :=
  u.kennelijkNietOntvankelijk || u.kennelijkOngegrond || u.afgezien || u.nietTijdigVerklaard ||
    (u.volledigTegemoet && !u.anderenGeschaad)

/-- Art. 7:2 lid 1 met 7:3: moet het bestuursorgaan de belanghebbende laten horen? -/
@[artikel "7:2" 1, artikel "7:3"]
def art7_2_horen (u : Hooruitzondering) : Bool := !art7_3_magAfzien u

/-- Art. 7:10 lid 1 en 3: de laatste dag om te beslissen: zes weken, of twaalf met een adviescommissie, na het einde van
de bezwaartermijn, en zes weken meer bij verdaging. Opschorting en verder uitstel (lid 2 en 4) staan er niet in. -/
@[artikel "7:10" 1, artikel "7:10" 3]
def art7_10_uitersteBeslisdag (eindeBezwaartermijn : Dag) (commissie verdaagd : Bool) : Option Dag :=
  AlgemeneTermijnenwet.einddag eindeBezwaartermijn
    (.weken ((if commissie then 12 else 6) + if verdaagd then 6 else 0))

/-- Art. 7:15 lid 2 en 3: kosten van het bezwaar worden alleen vergoed op tijdig verzoek, als zij redelijkerwijs zijn
gemaakt en het besluit wordt herroepen wegens onrechtmatigheid die aan het bestuursorgaan is te wijten. -/
@[artikel "7:15" 2, artikel "7:15" 3]
def art7_15_vergoeden (verzoekVoorBeslissing redelijkerwijs herroepen teWijten : Bool) : Bool :=
  verzoekVoorBeslissing && redelijkerwijs && herroepen && teWijten

end Wetgeving.Awb
