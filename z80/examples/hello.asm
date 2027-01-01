; CP/M で「Hello, Z80!」を 3 回表示する
bdos    equ 5
        org 0x100
start:  ld b,3
loop:   push bc
        ld de,msg
        ld c,9
        call bdos
        pop bc
        djnz loop
        ld ix,table
        ld a,(ix+1)
        ld (ix-1),a
        bit 7,(iy+2)
        jr nz,start
        ret
msg:    db "Hello, Z80!",13,10,"$"
table:  dw start, $-start, 0x1234
        ds 2
